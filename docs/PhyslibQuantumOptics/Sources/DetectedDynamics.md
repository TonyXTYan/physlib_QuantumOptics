# A counter with finite efficiency and independent background

Module `PhyslibQuantumOptics.Sources.DetectedDynamics`, source [`PhyslibQuantumOptics/Sources/DetectedDynamics.lean`](../../../PhyslibQuantumOptics/Sources/DetectedDynamics.lean).

## Overview

Monitor one radiative channel of a finite atom. A fraction η of its
jumps is recorded. Missed jumps still reset the atom. The other channels
remain unobserved. A background count of rate b leaves the state alone.

## Key results

* `split` recovers the unconditional master equation on forgetting the record.
* `noClick_cp` and `registered_cp` give completely positive maps for the
  unnormalised no-click state and the registered gain.
* `hasDerivAt_survival` gives the loss of probability per unit time.
* `countedRate` separates the bright photons and the independent background.

## Hypotheses

Use a constant Hermitian Hamiltonian in frequency units, a fixed finite
family of Markovian jumps and a counter with no dead time. Independent
thinning and Poisson background are the detector model. The state is
conditioned on the absence of a record, without renormalisation.

### `PhyslibQuantumOptics.Detector.gain`

The gain from a single jump operator.

```lean
def PhyslibQuantumOptics.Detector.gain.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def gain (A : M) : S := ContinuousLinearMap.mulLeftRight ℂ M A Aᴴ
```

### `PhyslibQuantumOptics.Detector.registered`

The monitored channel contributes with weight η. A background event
leaves the state unchanged.

```lean
def PhyslibQuantumOptics.Detector.registered.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def registered (J : κ → M) (a : κ) (η b : ℝ) : S :=
  (η : ℂ) • gain (J a) + (b : ℂ) • (1 : S)
```

### `PhyslibQuantumOptics.Detector.silent`

Generator between registered events.

```lean
def PhyslibQuantumOptics.Detector.silent.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) :
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def silent (H : M) (J : κ → M) (a : κ) (η b : ℝ) : S :=
  generator H J - registered J a η b
```

### `PhyslibQuantumOptics.Detector.noClick`

Unnormalised propagation conditional on no registered event.

```lean
def PhyslibQuantumOptics.Detector.noClick.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b t : ℝ) :
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def noClick (H : M) (J : κ → M) (a : κ) (η b t : ℝ) : S :=
  exp ((t : ℂ) • silent H J a η b)
```

### `PhyslibQuantumOptics.Detector.mass`

Real probability mass for a positive matrix.

```lean
def PhyslibQuantumOptics.Detector.mass.{u_1} {ι : Type u_1} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ
```

Definition:

```lean
def mass (ρ : M) : ℝ := ρ.trace.re
```

### `PhyslibQuantumOptics.Detector.countedRate`

Expected registered intensity at a given unnormalised state.

```lean
def PhyslibQuantumOptics.Detector.countedRate.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) (ρ : Matrix ι ι ℂ) : ℝ
```

Definition:

```lean
def countedRate (J : κ → M) (a : κ) (η b : ℝ) (ρ : M) : ℝ :=
  η * mass (J a * ρ * (J a)ᴴ) + b * mass ρ
```

### `PhyslibQuantumOptics.Detector.split`

Recovering every radiative gain restores the original dynamics.

```lean
theorem PhyslibQuantumOptics.Detector.split.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) :
  PhyslibQuantumOptics.Detector.silent H J a η b +
      PhyslibQuantumOptics.Detector.registered J a η b =
    PhyslibQuantumMechanics.Lindblad.generator H J
```

### `PhyslibQuantumOptics.Detector.registered_apply`

The positive contributions to a recorded click.

```lean
theorem PhyslibQuantumOptics.Detector.registered_apply.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) (ρ : Matrix ι ι ℂ) :
  (PhyslibQuantumOptics.Detector.registered J a η b) ρ =
    ↑η • (J a * ρ * (J a).conjTranspose) + ↑b • ρ
```

### `PhyslibQuantumOptics.Detector.silent_apply`

The gain that was lost to the record has been subtracted exactly once.

```lean
theorem PhyslibQuantumOptics.Detector.silent_apply.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ)
  (ρ : Matrix ι ι ℂ) :
  (PhyslibQuantumOptics.Detector.silent H J a η b) ρ =
    (PhyslibQuantumMechanics.Lindblad.generator H J) ρ - ↑η • (J a * ρ * (J a).conjTranspose) -
      ↑b • ρ
```

### `PhyslibQuantumOptics.Detector.mass_registered`

The intensity is the trace of the registered gain.

```lean
theorem PhyslibQuantumOptics.Detector.mass_registered.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) (ρ : Matrix ι ι ℂ) :
  PhyslibQuantumOptics.Detector.mass ((PhyslibQuantumOptics.Detector.registered J a η b) ρ) =
    PhyslibQuantumOptics.Detector.countedRate J a η b ρ
```

### `PhyslibQuantumOptics.Detector.mass_silent`

The rate at which the conditional trace decreases.

```lean
theorem PhyslibQuantumOptics.Detector.mass_silent.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ)
  (ρ : Matrix ι ι ℂ) :
  PhyslibQuantumOptics.Detector.mass ((PhyslibQuantumOptics.Detector.silent H J a η b) ρ) =
    -PhyslibQuantumOptics.Detector.countedRate J a η b ρ
```

### `PhyslibQuantumOptics.Detector.noClick_zero`

Conditional propagation begins at the supplied state.

```lean
theorem PhyslibQuantumOptics.Detector.noClick_zero.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ) :
  PhyslibQuantumOptics.Detector.noClick H J a η b 0 = 1
```

### `PhyslibQuantumOptics.Detector.hasDerivAt_noClick`

Between recorded events the state satisfies the monitored equation.

```lean
theorem PhyslibQuantumOptics.Detector.hasDerivAt_noClick.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ)
  (η b : ℝ) (ρ : Matrix ι ι ℂ) (t : ℝ) :
  HasDerivAt (fun s => (PhyslibQuantumOptics.Detector.noClick H J a η b s) ρ)
    ((PhyslibQuantumOptics.Detector.silent H J a η b)
      ((PhyslibQuantumOptics.Detector.noClick H J a η b t) ρ))
    t
```

### `PhyslibQuantumOptics.Detector.hasDerivAt_survival`

Loss of survival probability equals the rate of the first record.

```lean
theorem PhyslibQuantumOptics.Detector.hasDerivAt_survival.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ)
  (η b : ℝ) (ρ : Matrix ι ι ℂ) (t : ℝ) :
  HasDerivAt
    (fun s =>
      PhyslibQuantumOptics.Detector.mass ((PhyslibQuantumOptics.Detector.noClick H J a η b s) ρ))
    (-PhyslibQuantumOptics.Detector.countedRate J a η b
        ((PhyslibQuantumOptics.Detector.noClick H J a η b t) ρ))
    t
```

### `PhyslibQuantumOptics.Detector.registered_cp`

The gain for a count is completely positive.

```lean
theorem PhyslibQuantumOptics.Detector.registered_cp.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] (J : κ → Matrix ι ι ℂ) (a : κ) {η b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b) :
  MatrixMap.IsCompletelyPositive ↑(PhyslibQuantumOptics.Detector.registered J a η b)
```

Hypotheses:

- `hη : 0 ≤ η`
- `hb : 0 ≤ b`

### `PhyslibQuantumOptics.Detector.noClick_cp`

No recorded photon does not exclude unobserved jumps. The missed
fraction is retained in the gain and the background rate enters the drift.

```lean
theorem PhyslibQuantumOptics.Detector.noClick_cp.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η : ℝ}
  (hH : H.IsHermitian) (hη : η ≤ 1) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
  MatrixMap.IsCompletelyPositive ↑(PhyslibQuantumOptics.Detector.noClick H J a η b t)
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ≤ 1`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Detector.noClick_pos`

Conditional evolution of positive inputs for all nonnegative times.

```lean
theorem PhyslibQuantumOptics.Detector.noClick_pos.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η : ℝ}
  (hH : H.IsHermitian) (hη : η ≤ 1) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) : ((PhyslibQuantumOptics.Detector.noClick H J a η b t) ρ).PosSemidef
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ≤ 1`
- `ht : 0 ≤ t`
- `hρ : ρ.PosSemidef`
