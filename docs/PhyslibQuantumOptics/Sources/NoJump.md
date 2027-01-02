# First photon and renewal of the fluorescence rate

Module `PhyslibQuantumOptics.Sources.NoJump`, source [`PhyslibQuantumOptics/Sources/NoJump.lean`](../../../PhyslibQuantumOptics/Sources/NoJump.lean).

## Overview

Before the first emission the unnormalised state is `K(t) ρ K(t)†`, where
`K(t) = exp(t (−iH − J†J/2))`. Its trace gives the probability of no emission.
To recover the unconditional emission rate at time `t`, propagate this state
from time `u` to `t` under the full master equation. Differentiating in `u`
cancels the drift, leaving just the lost contribution of the first jump.

## Key results

* `integral_firstRate` gives the cumulative first-photon probability.
* `exp_le_survival` bounds the survival probability below by `exp(−Γt)`.
* `emitted_renewal` splits the unconditional rate into the first emission
  and the subsequent emissions from the reset ground state.

## Hypotheses

Use the driven two-level atom with a single Markovian radiative channel.
Every jump is counted with perfect efficiency and time resolution. Probabilities
use a positive trace-one input and forward time. A first photon need not arrive
with probability one, for instance with zero drive from the ground state.

### `PhyslibQuantumOptics.Fluorescence.noJumpAmplitude`

No-emission amplitude, including the non-Hermitian loss term.

```lean
def PhyslibQuantumOptics.Fluorescence.noJumpAmplitude (Γ Δ Ω t : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def noJumpAmplitude (Γ Δ Ω t : ℝ) : Mat :=
  exp ((t : ℂ) • drift (drive Δ Ω) (decay Γ))
```

### `PhyslibQuantumOptics.Fluorescence.noJump`

The state before any photon has been emitted, weighted by survival.

```lean
def PhyslibQuantumOptics.Fluorescence.noJump (Γ Δ Ω : ℝ) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat)
  (t : ℝ) : PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def noJump (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : Mat :=
  noJumpAmplitude Γ Δ Ω t * ρ * (noJumpAmplitude Γ Δ Ω t)ᴴ
```

### `PhyslibQuantumOptics.Fluorescence.survival`

Probability of no photon through time `t` for a density matrix at time zero.

```lean
def PhyslibQuantumOptics.Fluorescence.survival (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) : ℝ
```

Definition:

```lean
def survival (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  (noJump Γ Δ Ω ρ t).trace.re
```

### `PhyslibQuantumOptics.Fluorescence.firstRate`

Density of the first emission, before renewing from the ground state.

```lean
def PhyslibQuantumOptics.Fluorescence.firstRate (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) : ℝ
```

Definition:

```lean
def firstRate (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  jumpRate Γ (noJump Γ Δ Ω ρ t)
```

### `PhyslibQuantumOptics.Fluorescence.emitted`

Instantaneous emission rate, including all earlier jumps.

```lean
def PhyslibQuantumOptics.Fluorescence.emitted (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) : ℝ
```

Definition:

```lean
def emitted (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  jumpRate Γ (propagate Γ Δ Ω t ρ)
```

### `PhyslibQuantumOptics.Fluorescence.noJump_zero`

Before any time has elapsed the conditional state equals the input.

```lean
theorem PhyslibQuantumOptics.Fluorescence.noJump_zero (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ 0 = ρ
```

### `PhyslibQuantumOptics.Fluorescence.noJump_posSemidef`

Propagation without a jump preserves positivity of the weighted state.

```lean
theorem PhyslibQuantumOptics.Fluorescence.noJump_posSemidef {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (Γ Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ) (t : ℝ) :
  Matrix.PosSemidef (PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ t)
```

Hypotheses:

- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Fluorescence.firstRate_nonneg`

The first-emission density is nonnegative for every positive input.

```lean
theorem PhyslibQuantumOptics.Fluorescence.firstRate_nonneg {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (Γ Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ) (t : ℝ) :
  0 ≤ PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ t
```

Hypotheses:

- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Fluorescence.hasDerivAt_noJump`

Removing the gain term from the Lindblad equation gives exactly the
derivative of the state weighted by survival.

```lean
theorem PhyslibQuantumOptics.Fluorescence.hasDerivAt_noJump (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) :
  HasDerivAt (PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ)
    ((PhyslibQuantumMechanics.Lindblad.generator (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.decay Γ))
        (PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ t) -
      PhyslibQuantumMechanics.AtomicPhysics.decay Γ () *
          PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ t *
        Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.decay Γ ()))
    t
```

### `PhyslibQuantumOptics.Fluorescence.firstRate_continuous`

The first-emission density varies continuously with time.

```lean
theorem PhyslibQuantumOptics.Fluorescence.firstRate_continuous (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  Continuous (PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ)
```

### `PhyslibQuantumOptics.Fluorescence.emitted_continuous`

The rate including all intervening emissions is continuous in time.

```lean
theorem PhyslibQuantumOptics.Fluorescence.emitted_continuous (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  Continuous (PhyslibQuantumOptics.Fluorescence.emitted Γ Δ Ω ρ)
```

### `PhyslibQuantumOptics.Fluorescence.hasDerivAt_survival`

The lost trace per unit time is the first-photon density.

```lean
theorem PhyslibQuantumOptics.Fluorescence.hasDerivAt_survival (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) :
  HasDerivAt (PhyslibQuantumOptics.Fluorescence.survival Γ Δ Ω ρ)
    (-PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ t) t
```

### `PhyslibQuantumOptics.Fluorescence.integral_firstRate`

The first-photon density accounts for all probability lost to emission.

```lean
theorem PhyslibQuantumOptics.Fluorescence.integral_firstRate {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (Γ Δ Ω : ℝ) (h1 : Matrix.trace ρ = 1) (t : ℝ) :
  ∫ (u : ℝ) in 0..t, PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ u =
    1 - PhyslibQuantumOptics.Fluorescence.survival Γ Δ Ω ρ t
```

Hypotheses:

- `h1 : Matrix.trace ρ = 1`

### `PhyslibQuantumOptics.Fluorescence.firstRate_le`

The instantaneous loss rate is at most Γ times the surviving probability.

```lean
theorem PhyslibQuantumOptics.Fluorescence.firstRate_le {Γ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ t ≤
    Γ * PhyslibQuantumOptics.Fluorescence.survival Γ Δ Ω ρ t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Fluorescence.exp_le_survival`

The probability of no emission is at least that for a constantly excited atom.

```lean
theorem PhyslibQuantumOptics.Fluorescence.exp_le_survival {Γ t : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) (ht : 0 ≤ t) :
  Real.exp (-(Γ * t)) ≤ PhyslibQuantumOptics.Fluorescence.survival Γ Δ Ω ρ t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.integral_firstRate_lt_one`

There is a strictly positive probability of no jump in any finite observation window.

```lean
theorem PhyslibQuantumOptics.Fluorescence.integral_firstRate_lt_one {Γ t : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) (ht : 0 ≤ t) :
  ∫ (u : ℝ) in 0..t, PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ u < 1
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.first_reset`

A first count at time `u` resets the atom to the ground state. Its
unnormalised weight is precisely the first-count density.

```lean
theorem PhyslibQuantumOptics.Fluorescence.first_reset {Γ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (u : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.decay Γ () *
        PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ u *
      Matrix.conjTranspose (PhyslibQuantumMechanics.AtomicPhysics.decay Γ ()) =
    PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ u •
      PhyslibQuantumMechanics.AtomicPhysics.ground
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Fluorescence.emitted_renewal`

A photon at `t` is either the first, or follows a first photon at `u`
and evolution from the ground state for the remaining time. The identity
holds algebraically for all real `t` and describes counts for `t ≥ 0`.

```lean
theorem PhyslibQuantumOptics.Fluorescence.emitted_renewal {Γ : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.emitted Γ Δ Ω ρ t =
    PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ t +
      ∫ (u : ℝ) in 0..t,
        PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ u *
          PhyslibQuantumOptics.Fluorescence.emitted Γ Δ Ω
            PhyslibQuantumMechanics.AtomicPhysics.ground (t - u)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
