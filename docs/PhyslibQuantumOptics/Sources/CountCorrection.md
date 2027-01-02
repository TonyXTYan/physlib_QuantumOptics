# First finite-time correction to the Mandel parameter

Module `PhyslibQuantumOptics.Sources.CountCorrection`, source [`PhyslibQuantumOptics/Sources/CountCorrection.lean`](../../../PhyslibQuantumOptics/Sources/CountCorrection.lean).

## Overview

Integrate the departure of the conditional count surplus from its
long-time value. A second linear functional on the Bloch vector gives
this integral exactly from the endpoint of the ground-state recovery.
Its stationary value A determines the correction 2A/T to the Mandel
parameter. The remaining error is exponentially small.

## Key results

* `countCorrection` gives A in terms of the linewidth, detuning and drive.
* `integrated_surplus_bound` bounds the error in the integrated surplus
  by exp(−ΓT/2)/Γ, uniformly in detuning and Rabi frequency.
* `mandel_correction_bound` bounds the finite-window parameter about
  Q∞ + 2A/T for every positive duration.
* `mandel_correction_limit` identifies the coefficient of 1/T.

## Hypotheses

Use the stationary ideal counting moments of `CountWindows` for one
two-level emitter, with constant nonzero drive, arbitrary detuning,
positive population decay rate Γ and no additional dephasing.

### `PhyslibQuantumOptics.Fluorescence.countCorrection`

Half the coefficient of 1/T in the Mandel parameter. This quantity
has units of time and can have either sign.

```lean
def PhyslibQuantumOptics.Fluorescence.countCorrection (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def countCorrection (Γ Δ Ω : ℝ) : ℝ :=
  Ω ^ 2 * ((3 * Γ ^ 2 - 4 * Δ ^ 2) ^ 2 - 2 * (Γ ^ 2 + 4 * Δ ^ 2) * width Γ Δ Ω) /
    (Γ * width Γ Δ Ω ^ 3)
```

### `PhyslibQuantumOptics.Fluorescence.integrated_surplus_bound`

The departure of the integrated surplus from its asymptotic straight line.
The bound is uniform in the detuning and drive.

```lean
theorem PhyslibQuantumOptics.Fluorescence.integrated_surplus_bound {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (hT : 0 ≤ T) :
  |(∫ (t : ℝ) in 0..T,
          PhyslibQuantumOptics.Fluorescence.surplus Γ Δ Ω t -
            PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω) -
        PhyslibQuantumOptics.Fluorescence.countCorrection Γ Δ Ω| ≤
    Real.exp (-(Γ * T) / 2) / Γ
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.mandel_correction_bound`

Adding the explicit 1/T correction leaves an exponentially small error.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_correction_bound {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (hT : 0 < T) :
  |PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T -
        (PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω +
          2 * PhyslibQuantumOptics.Fluorescence.countCorrection Γ Δ Ω / T)| ≤
    2 * Real.exp (-(Γ * T) / 2) / (Γ * T)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`

### `PhyslibQuantumOptics.Fluorescence.mandel_correction_limit`

Twice `countCorrection` is the exact coefficient of 1/T.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_correction_limit {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) :
  Filter.Tendsto
    (fun T =>
      T *
        (PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T -
          PhyslibQuantumOptics.Fluorescence.longQ Γ Δ Ω))
    Filter.atTop (nhds (2 * PhyslibQuantumOptics.Fluorescence.countCorrection Γ Δ Ω))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
