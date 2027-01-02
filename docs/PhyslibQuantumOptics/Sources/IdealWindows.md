# A pair of ideal fluorescence records

Module `PhyslibQuantumOptics.Sources.IdealWindows`, source [`PhyslibQuantumOptics/Sources/IdealWindows.lean`](../../../PhyslibQuantumOptics/Sources/IdealWindows.lean).

## Overview

For the driven two-level atom the trace of a count map agrees with the
renewal formula in `CountLaw`. Retaining the map itself gives the state
passed into a later window. During an intervening gap the atom evolves
with all its emissions present, although none of them is included in the
two counts.

## Key results

* `prob_eq_photonCount` connects the count maps to the renewal law.
* `pair_law` gives a normalised distribution and both marginals.
* `pair_empty` expresses the chance of two empty records as a trace of
  successive no-emission, full and no-emission evolutions.
* `adjacent_sum` recovers the longer-window law by adding adjacent counts.
* `pair_tail` controls the mass outside a rectangular count table.

## Hypotheses

Use one stationary atom with positive linewidth, fixed drive and
detuning, immediate radiative reset and an ideal counter. Durations and
gaps are nonnegative. Zero drive and zero durations are allowed.

### `PhyslibQuantumOptics.Fluorescence.Ideal.gain`

One registered emission in the radiative channel.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.gain (Γ : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat →L[ℂ] PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def gain (Γ : ℝ) : Op :=
  ContinuousLinearMap.mulLeftRight ℂ Mat (decay Γ ()) (decay Γ ())ᴴ
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.quiet`

The master equation without the gain from a photon count.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.quiet (Γ Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Mat →L[ℂ] PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def quiet (Γ Δ Ω : ℝ) : Op := generator (drive Δ Ω) (decay Γ) - gain Γ
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.quiet_eq`

The no-count semigroup agrees with propagation by the effective
non-Hermitian Hamiltonian.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.quiet_eq (Γ Δ Ω : ℝ)
  (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) (t : ℝ) :
  (NormedSpace.exp (↑t • PhyslibQuantumOptics.Fluorescence.Ideal.quiet Γ Δ Ω)) ρ =
    PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω ρ t
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.full_eq`

Removing the record restores the full Lindblad evolution.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.full_eq (Γ Δ Ω t : ℝ) :
  NormedSpace.exp
      (↑t •
        (PhyslibQuantumOptics.Fluorescence.Ideal.quiet Γ Δ Ω +
          PhyslibQuantumOptics.Fluorescence.Ideal.gain Γ)) =
    PhyslibQuantumMechanics.Lindblad.evolve (PhyslibQuantumMechanics.AtomicPhysics.drive Δ Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.decay Γ) t
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.counter`

Ideal counter with a prescribed observation duration.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.counter (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
  PhyslibQuantumOptics.Counting.Window (Fin 2)
```

Definition:

```lean
def counter (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : Window (Fin 2) :=
  window (quiet Γ Δ Ω) (gain Γ) ht
    (fun u _ ρ hρ => by rw [quiet_eq]; exact noJump_posSemidef Γ Δ Ω hρ u)
    (fun {_} hρ => hρ.mul_mul_conjTranspose_same (decay Γ ()))
    (fun ρ => by rw [full_eq, trace_evolve_of_matrix])
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.total_fixed`

The sum of all outcome maps leaves a stationary input unchanged.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.total_fixed {Γ t : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) :
  (PhyslibQuantumOptics.Fluorescence.Ideal.counter Γ Δ Ω ht).total
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) =
    PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.Ideal.prob_eq_photonCount`

The real trace of each ideal count map is precisely the renewal
probability from the original single-window calculation.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.prob_eq_photonCount {Γ t : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ)
  (ht : 0 ≤ t) (n : ℕ) :
  (PhyslibQuantumOptics.Fluorescence.Ideal.counter Γ Δ Ω ht).prob
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) n =
    PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω t n
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.Ideal.pair`

Ideal observations of durations t and s, separated by a gap of length g.
The atom starts at stationarity and is left undisturbed in the gap.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.pair (Γ Δ Ω t g s : ℝ) (n m : ℕ) : ℝ
```

Definition:

```lean
def pair (Γ Δ Ω t g s : ℝ) (n m : ℕ) : ℝ :=
  (branch (quiet Γ Δ Ω) (gain Γ) m s (propagate Γ Δ Ω g
    (branch (quiet Γ Δ Ω) (gain Γ) n t (stationary Γ Δ Ω)))).trace.re
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.pair_law`

Both marginals are the original count laws. Their joint distribution
has total mass one with the atom carried from one window to the next.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.pair_law {Γ t g s : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t)
  (hg : 0 ≤ g) (hs : 0 ≤ s) :
  (∀ (n m : ℕ), 0 ≤ PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s n m) ∧
    HasSum (fun p => PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s p.1 p.2) 1 ∧
      (∀ (n : ℕ),
          HasSum (PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s n)
            (PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω t n)) ∧
        ∀ (m : ℕ),
          HasSum (fun n => PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s n m)
            (PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω s m)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`

### `PhyslibQuantumOptics.Fluorescence.Ideal.pair_empty`

Silence during each observation does not exclude emissions during
the gap. Only the evolution in that gap contains the jump gain.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.pair_empty (Γ Δ Ω t g s : ℝ) :
  PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s 0 0 =
    PhyslibQuantumOptics.Fluorescence.survival Γ Δ Ω
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω g
        (PhyslibQuantumOptics.Fluorescence.noJump Γ Δ Ω
          (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω) t))
      s
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_sum`

For adjacent windows, summing all pairs whose counts add to k gives
the count probability for the whole interval.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_sum {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω t s : ℝ) (k : ℕ) :
  ∑ n ∈ Finset.range (k + 1), PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t 0 s n (k - n) =
    PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω (t + s) k
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.Ideal.pair_tail`

For a rectangular count table the omitted probability is bounded by
the sum of the two single-window bounds. The gap can have any length.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.pair_tail {Γ t g s : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t)
  (hg : 0 ≤ g) (hs : 0 ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N M : ℕ) :
  |1 -
        ∑ n ∈ Finset.range (N + 1),
          ∑ m ∈ Finset.range (M + 1),
            PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s n m| ≤
    Real.exp (a * t) * (Γ / (Γ + a)) ^ (N + 1) + Real.exp (b * s) * (Γ / (Γ + b)) ^ (M + 1)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`
- `ha : 0 ≤ a`
- `hb : 0 ≤ b`

### `PhyslibQuantumOptics.Fluorescence.Ideal.pair_tail_twenty`

Keeping 0 through 160 in each of two ideal windows no longer than
twenty lifetimes omits less than 10⁻⁸⁴ of the joint probability.
This does not control rounding error or the error in weighted moments.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.pair_tail_twenty {Γ t g s : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ)
  (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) (h₁ : Γ * t ≤ 20) (h₂ : Γ * s ≤ 20) :
  |1 -
        ∑ n ∈ Finset.range (160 + 1),
          ∑ m ∈ Finset.range (160 + 1),
            PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s n m| <
    1e-84
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`
- `h₁ : Γ * t ≤ 20`
- `h₂ : Γ * s ≤ 20`
