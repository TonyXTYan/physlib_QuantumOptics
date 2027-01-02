# Antibunching and fluctuations in a counting window

Module `PhyslibQuantumOptics.Sources.CountWindows`, source [`PhyslibQuantumOptics/Sources/CountWindows.lean`](../../../PhyslibQuantumOptics/Sources/CountWindows.lean).

## Overview

A single emitter has zero ideal coincidence at zero delay. That fact
alone does not determine the variance of the number of counts in a long
window. The integrated correlation does. With the laser sufficiently far
from resonance, a two-level emitter has excess count noise even though
it is perfectly antibunched at the origin.

## Key results

* `mandel_eq` expresses the finite-window Mandel parameter in terms of
  the cumulative excess following one count.
* `mandel_bound` certifies its error at any duration T > 0.
* `mandel_limit` and `limit_range` give the closed form and the bounds
  −3/4 ≤ Q∞ < 1/4.
* `minimum_iff` identifies the unique minimiser up to the sign of the drive.

## Hypotheses

Use the stationary ideal photon-counting regression model. In a
window of duration T the first moment is the rate times T, and the
second factorial moment is the integral of the ordered pair density
over distinct times. The companion CountLaw module derives these
moments for an ideal quantum jump count in one window. Neither
result assumes a detector model with inefficiency or dead time.
The drive is nonzero, Γ > 0 and all frequencies are angular.

### `PhyslibQuantumOptics.Fluorescence.factorialMoment`

Predicted second factorial moment E[N(N−1)]. Integrate first over
the delay since the earlier photon and then over the later time.
The two orderings have equal weight.

```lean
def PhyslibQuantumOptics.Fluorescence.factorialMoment (Γ Δ Ω T : ℝ) : ℝ
```

Definition:

```lean
def factorialMoment (Γ Δ Ω T : ℝ) :=
  2 * ∫ t in (0 : ℝ)..T, ∫ u in (0 : ℝ)..t, single Γ Δ Ω ^ 2 * correlation Γ Δ Ω u
```

### `PhyslibQuantumOptics.Fluorescence.mandel`

Mandel parameter (Var N − E N) / E N under the stated model for the moments.

```lean
def PhyslibQuantumOptics.Fluorescence.mandel (Γ Δ Ω T : ℝ) : ℝ
```

Definition:

```lean
def mandel (Γ Δ Ω T : ℝ) :=
  (factorialMoment Γ Δ Ω T - (single Γ Δ Ω * T) ^ 2) / (single Γ Δ Ω * T)
```

### `PhyslibQuantumOptics.Fluorescence.longQ`

Limiting Mandel parameter for a long observation.

```lean
def PhyslibQuantumOptics.Fluorescence.longQ (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def longQ (Γ Δ Ω : ℝ) := 2 * excess Γ Δ Ω
```

### `PhyslibQuantumOptics.Fluorescence.correlation_continuous`

The population ratio is continuous in the delay at every detuning.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_continuous {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) : Continuous (PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.surplus_continuous`

The accumulated conditional excess is continuous in the window duration.

```lean
theorem PhyslibQuantumOptics.Fluorescence.surplus_continuous {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  Continuous (PhyslibQuantumOptics.Fluorescence.surplus Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.mandel_eq`

The window average of the conditional excess, counting both orders.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_eq {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 < T) :
  PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T =
    (2 * ∫ (t : ℝ) in 0..T, PhyslibQuantumOptics.Fluorescence.surplus Γ Δ Ω t) / T
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`

### `PhyslibQuantumOptics.Fluorescence.mandel_bound`

Finite-window guarantee with no restriction on the detuning.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_bound {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 < T) :
  |PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T -
        PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω| ≤
    2 * (1 - Real.exp (-(Γ * T) / 2)) / (Γ * T)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`

### `PhyslibQuantumOptics.Fluorescence.mandel_limit`

At long times the Mandel parameter is twice the integrated excess after reset.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_limit {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  Filter.Tendsto (PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω) Filter.atTop
    (nhds (PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.limit_range`

Limiting noise lies above −3/4 and strictly below 1/4.
The bounds concern Q, with zero corresponding to Poisson variance.

```lean
theorem PhyslibQuantumOptics.Fluorescence.limit_range {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  -(3 / 4) ≤ PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω ∧
    PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω < 1 / 4
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.minimum_iff`

The least noise occurs at unit saturation on resonance.

```lean
theorem PhyslibQuantumOptics.Fluorescence.minimum_iff {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω = -(3 / 4) ↔ Δ = 0 ∧ 2 * Ω ^ 2 = Γ ^ 2
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.positive_iff`

The sign changes at twice the absolute detuning equal to √3 Γ.

```lean
theorem PhyslibQuantumOptics.Fluorescence.positive_iff {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  0 < PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω ↔ 3 * Γ ^ 2 < 4 * Δ ^ 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
