# An ideal count distribution for a driven two-level atom

Module `PhyslibQuantumOptics.Sources.CountLaw`, source [`PhyslibQuantumOptics/Sources/CountLaw.lean`](../../../PhyslibQuantumOptics/Sources/CountLaw.lean).

## Overview

Start the emitter in its stationary state. Propagate without a jump
until the first emission. After that, every jump leaves the atom in
the ground state. The successive waiting laws determine probabilities
for every count in a finite time interval.

The usual integrated correlation formula for the second factorial
moment follows from these probabilities. It holds even when a further
photon may occur between the two photons being counted.

## Key results

* `count_law` proves nonnegativity and normalisation, then computes
  the mean and second factorial moment as sums over the actual counts.
* `variance_sum` identifies the centred variance with the expression
  used for the finite-window Mandel parameter.
* `mandel_gt_neg_one` rules out a noiseless count at positive intensity.

## Hypotheses

Use the two-level radiative jump model and the Born rule for the
first emission. Each emission resets the emitter with no delay and
the detector counts every photon. The distribution is for a single
window, with no detector background, dead time or jitter.

### `PhyslibQuantumOptics.Fluorescence.recoveryMean`

Mean number of emissions from the ground state up to time t.

```lean
def PhyslibQuantumOptics.Fluorescence.recoveryMean (Γ Δ Ω : ℝ) : ℝ → ℝ
```

Definition:

```lean
def recoveryMean (Γ Δ Ω : ℝ) : ℝ → ℝ :=
  conv (emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) (fun _ => 1)
```

### `PhyslibQuantumOptics.Fluorescence.recovery_emitted`

The unconditioned emission density after a reset includes any
number of intervening events.

```lean
theorem PhyslibQuantumOptics.Fluorescence.recovery_emitted {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground t =
    PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω *
      PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.centred`

Taking the first two factorial moments of a count law gives the
centred second moment without any interchange of infinite sums.

```lean
theorem PhyslibQuantumOptics.Fluorescence.centred {p : ℕ → ℝ} {μ F : ℝ} (hn : HasSum p 1)
  (hm : HasSum (fun n => p n * ↑n) μ) (hF : HasSum (fun n => p n * (↑n * (↑n - 1))) F) :
  HasSum (fun n => p n * (↑n - μ) ^ 2) (F + μ - μ ^ 2)
```

Hypotheses:

- `hn : HasSum p 1`
- `hm : HasSum (fun n => p n * ↑n) μ`
- `hF : HasSum (fun n => p n * (↑n * (↑n - 1))) F`

### `PhyslibQuantumOptics.Fluorescence.photonCount`

Probability of n photons in [0,T] starting at stationarity.

```lean
def PhyslibQuantumOptics.Fluorescence.photonCount (Γ Δ Ω T : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
def photonCount (Γ Δ Ω T : ℝ) (n : ℕ) :=
  count (firstRate Γ Δ Ω (stationary Γ Δ Ω))
    (firstRate Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) n T
```

### `PhyslibQuantumOptics.Fluorescence.no_count_bound`

A finite observation can miss all the emissions.

```lean
theorem PhyslibQuantumOptics.Fluorescence.no_count_bound {Γ T : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hT : 0 ≤ T) :
  Real.exp (-(Γ * T)) ≤ PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.count_law`

The quantum jump law gives the first moment and the integrated
two-time correlation as its second factorial moment.

```lean
theorem PhyslibQuantumOptics.Fluorescence.count_law {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 ≤ T) :
  (∀ (n : ℕ), 0 ≤ PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T n) ∧
    HasSum (PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T) 1 ∧
      HasSum (fun n => PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T n * ↑n)
          (PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * T) ∧
        HasSum (fun n => PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T n * (↑n * (↑n - 1)))
          (PhyslibQuantumOptics.Fluorescence.factorialMoment Γ Δ Ω T)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.variance_sum`

The finite-window Q really is the excess variance per expected count.

```lean
theorem PhyslibQuantumOptics.Fluorescence.variance_sum {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 < T) :
  HasSum
    (fun n =>
      PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T n *
        (↑n - PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * T) ^ 2)
    ((1 + PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T) *
      (PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * T))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`

### `PhyslibQuantumOptics.Fluorescence.fano_lower`

Keeping only the zero-count term bounds the Fano factor away from
zero in every finite window of positive mean.

```lean
theorem PhyslibQuantumOptics.Fluorescence.fano_lower {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 < T) :
  Real.exp (-(Γ * T)) * (PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * T) ≤
    1 + PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`

### `PhyslibQuantumOptics.Fluorescence.mandel_gt_neg_one`

An ideal count with positive mean cannot be deterministic.

```lean
theorem PhyslibQuantumOptics.Fluorescence.mandel_gt_neg_one {Γ Ω T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (hT : 0 < T) : -1 < PhyslibQuantumOptics.Fluorescence.mandel Γ Δ Ω T
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 < T`
