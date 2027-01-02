# The distribution seen by an inefficient photon counter

Module `PhyslibQuantumOptics.Sources.CountResponse`, source [`PhyslibQuantumOptics/Sources/CountResponse.lean`](../../../PhyslibQuantumOptics/Sources/CountResponse.lean).

## Overview

A detector that independently keeps a fraction η of the photons and
adds Poisson counts of rate b changes the counting variable from z to
1−η+ηz and contributes a factor exp(bt(z−1)). Here that rule holds for
the final state as well as for the probabilities. A second observation
can use the state left by the first.

## Key results

* `countWindow` constructs the positive, normalised counting instrument.
* `response` gives the operator generating function at every complex z.
* `generating_pair` and `pair_response` apply the rule to joint counts.
* `missed` expresses the silent state as a weighted sum over the true
  bright counts, including all paths with missed photons.
* `pair_law` gives a joint probability distribution with a free gap.

## Hypotheses

Use the finite Lindblad model of `DetectedDynamics`. The ideal count
refers to one chosen channel. Other channels remain unobserved. The
counter has no memory, saturation, dead time or timing error. During
the gap between gates the atom continues to evolve.

### `PhyslibQuantumOptics.Detector.generating`

The series of count-conditioned state maps converges in operator
norm for every complex counting variable.

```lean
theorem PhyslibQuantumOptics.Detector.generating.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
  HasSum (fun n => z ^ n • PhyslibQuantumOptics.Counting.branch D J n t)
    (NormedSpace.exp (↑t • (D + z • J)))
```

Hypotheses:

- `[CompleteSpace E]`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Detector.counts`

The state map for each possible number of registered events.

```lean
def PhyslibQuantumOptics.Detector.counts.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b T : ℝ)
  (n : ℕ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def counts (H : M) (J : κ → M) (a : κ) (η b T : ℝ) (n : ℕ) : S :=
  branch (silent H J a η b) (registered J a η b) n T
```

### `PhyslibQuantumOptics.Detector.countWindow`

Record probabilities come from a count instrument with positive
outputs, a convergent operator series and a trace-preserving total.

```lean
def PhyslibQuantumOptics.Detector.countWindow.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} {η b T : ℝ} (J : κ → Matrix ι ι ℂ) (a : κ)
  (hH : H.IsHermitian) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hT : 0 ≤ T) :
  PhyslibQuantumOptics.Counting.Window ι
```

Definition:

```lean
def countWindow (J : κ → M) (a : κ) (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hT : 0 ≤ T) : Window ι :=
  window (silent H J a η b) (registered J a η b) hT
    (fun _ ht {_} hρ => noClick_pos J a hH hη.2 b ht hρ)
    (fun {_} hρ => (registered_cp J a hη.1 hb).IsPositive hρ)
    (fun ρ => by rw [split]; exact trace_evolve_of_matrix H J T ρ)
```

### `PhyslibQuantumOptics.Detector.countWindow_total`

Forgetting the readout leaves the original atom dynamics.

```lean
theorem PhyslibQuantumOptics.Detector.countWindow_total.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η b T : ℝ}
  (hH : H.IsHermitian) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hT : 0 ≤ T) :
  (PhyslibQuantumOptics.Detector.countWindow J a hH hη hb hT).total =
    PhyslibQuantumMechanics.Lindblad.evolve H J T
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ∈ Set.Icc 0 1`
- `hb : 0 ≤ b`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Detector.generatingMap`

A sum of the state maps weighted by powers of z.

```lean
def PhyslibQuantumOptics.Detector.generatingMap.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b T : ℝ)
  (z : ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def generatingMap (H : M) (J : κ → M) (a : κ) (η b T : ℝ) (z : ℂ) : S :=
  ∑' n, z^n • counts H J a η b T n
```

### `PhyslibQuantumOptics.Detector.response`

Independent thinning and the extra Poisson factor, before taking
the trace. The equality is uniform in the initial state.

```lean
theorem PhyslibQuantumOptics.Detector.response.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (J : κ → Matrix ι ι ℂ) (a : κ) (H : Matrix ι ι ℂ) (η b : ℝ) {t : ℝ}
  (ht : 0 ≤ t) (z : ℂ) :
  PhyslibQuantumOptics.Detector.generatingMap H J a η b t z =
    Complex.exp (↑t * ↑b * (z - 1)) •
      PhyslibQuantumOptics.Detector.generatingMap H J a 1 0 t (1 - ↑η + ↑η * z)
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Detector.pairMap`

A generating function in the two gate variables. Retaining the
state between gates allows correlations at arbitrary separation.

```lean
def PhyslibQuantumOptics.Detector.pairMap.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b μ c T G U : ℝ)
  (z w : ℂ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def pairMap (H : M) (J : κ → M) (a : κ) (η b μ c T G U : ℝ) (z w : ℂ) : S :=
  generatingMap H J a μ c U w * evolve H J G * generatingMap H J a η b T z
```

### `PhyslibQuantumOptics.Detector.generating_pair`

Convergence of the two-variable series in operator norm, with the
first index denoting the earlier gate.

```lean
theorem PhyslibQuantumOptics.Detector.generating_pair.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (J : κ → Matrix ι ι ℂ) (a : κ) {T U : ℝ} (H : Matrix ι ι ℂ)
  (η b μ c G : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (z w : ℂ) :
  HasSum
    (fun p =>
      (z ^ p.1 * w ^ p.2) •
        (PhyslibQuantumOptics.Detector.counts H J a μ c U p.2 *
            PhyslibQuantumMechanics.Lindblad.evolve H J G *
          PhyslibQuantumOptics.Detector.counts H J a η b T p.1))
    (PhyslibQuantumOptics.Detector.pairMap H J a η b μ c T G U z w)
```

Hypotheses:

- `hT : 0 ≤ T`
- `hU : 0 ≤ U`

### `PhyslibQuantumOptics.Detector.pair_response`

Independent thinning and independent backgrounds transform the
two counting variables separately, even when the gates are correlated.

```lean
theorem PhyslibQuantumOptics.Detector.pair_response.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (J : κ → Matrix ι ι ℂ) (a : κ) {T U : ℝ} (H : Matrix ι ι ℂ)
  (η b μ c G : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (z w : ℂ) :
  PhyslibQuantumOptics.Detector.pairMap H J a η b μ c T G U z w =
    Complex.exp (↑T * ↑b * (z - 1) + ↑U * ↑c * (w - 1)) •
      PhyslibQuantumOptics.Detector.pairMap H J a 1 0 1 0 T G U (1 - ↑η + ↑η * z) (1 - ↑μ + ↑μ * w)
```

Hypotheses:

- `hT : 0 ≤ T`
- `hU : 0 ≤ U`

### `PhyslibQuantumOptics.Detector.missed`

Absence of a detector click includes the true zero-count branch
and every positive count missed by the detector.

```lean
theorem PhyslibQuantumOptics.Detector.missed.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (J : κ → Matrix ι ι ℂ) (a : κ) (H : Matrix ι ι ℂ) (η b : ℝ) {t : ℝ}
  (ht : 0 ≤ t) :
  HasSum
    (fun n =>
      (↑(Real.exp (-b * t)) * (1 - ↑η) ^ n) • PhyslibQuantumOptics.Detector.counts H J a 1 0 t n)
    (PhyslibQuantumOptics.Detector.noClick H J a η b t)
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Detector.pair`

The two observed counts with the same driving field through the gap.

```lean
def PhyslibQuantumOptics.Detector.pair.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b T G U : ℝ)
  (ρ : Matrix ι ι ℂ) (n m : ℕ) : ℝ
```

Definition:

```lean
def pair (H : M) (J : κ → M) (a : κ) (η b T G U : ℝ) (ρ : M) (n m : ℕ) : ℝ :=
  mass (counts H J a η b U m (evolve H J G (counts H J a η b T n ρ)))
```

### `PhyslibQuantumOptics.Detector.pair_law`

Positive weights summing to one over the two recorded counts.

```lean
theorem PhyslibQuantumOptics.Detector.pair_law.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η b T G U : ℝ}
  (hH : H.IsHermitian) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
  {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
  (∀ (n m : ℕ), 0 ≤ PhyslibQuantumOptics.Detector.pair H J a η b T G U ρ n m) ∧
    HasSum (fun p => PhyslibQuantumOptics.Detector.pair H J a η b T G U ρ p.1 p.2) 1
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ∈ Set.Icc 0 1`
- `hb : 0 ≤ b`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`

### `PhyslibQuantumOptics.Detector.pair_empty`

Two empty windows propagate the unnormalised state through both
gates and the intervening unobserved gap.

```lean
theorem PhyslibQuantumOptics.Detector.pair_empty.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (J : κ → Matrix ι ι ℂ) (a : κ) (H : Matrix ι ι ℂ) (η b T G U : ℝ)
  (ρ : Matrix ι ι ℂ) :
  PhyslibQuantumOptics.Detector.pair H J a η b T G U ρ 0 0 =
    PhyslibQuantumOptics.Detector.mass
      ((PhyslibQuantumOptics.Detector.noClick H J a η b U)
        ((PhyslibQuantumMechanics.Lindblad.evolve H J G)
          ((PhyslibQuantumOptics.Detector.noClick H J a η b T) ρ)))
```
