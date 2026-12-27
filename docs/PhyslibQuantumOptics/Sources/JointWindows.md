# Joint counts with an unobserved gap

Module `PhyslibQuantumOptics.Sources.JointWindows`, source [`PhyslibQuantumOptics/Sources/JointWindows.lean`](../../../PhyslibQuantumOptics/Sources/JointWindows.lean).

## Overview

Passing a conditional state from one window to the next retains the
memory of a photon source. After n counts the trace of that state is
the probability of n, so there is no division by a possibly zero
probability. During an unobserved gap use a trace-preserving map,
for instance a full master equation evolution.

## Key results

* `branch_nonneg` proves positivity even for a state with extra classical labels.
* `window` constructs count maps from a no-count generator and jump.
* `joint_law` proves that the two-window probabilities sum to one.
* `joint_first` and `joint_second` recover the marginal laws.
* `joint_of_reset` proves factorisation for a gap that resets the source.
* `joint_conditional` gives the law for a second observation conditional
  on the first count, when that count has positive probability.

## Hypotheses

Use a finite-dimensional state, a positive registered jump and
positive no-count evolution. Ignoring the counts must preserve trace.
The probability laws use positive input of trace one. Only positivity
on this state space is required. Complete positivity on arbitrary
extensions is a separate question. The two windows can use different
apparatus and the gap can have any duration, including zero.

### `PhyslibQuantumOptics.Counting.weight`

The real trace used for the weight of an unnormalised state.

```lean
def PhyslibQuantumOptics.Counting.weight.{u_2} (ι : Type u_2) [Fintype ι] [DecidableEq ι] :
  Matrix ι ι ℂ →L[ℝ] ℝ
```

Definition:

```lean
def weight (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((traceLinearMap ι ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
```

### `PhyslibQuantumOptics.Counting.branch_nonneg`

Positivity of every count map follows by integrating the positive
states associated with all possible first count times.

```lean
theorem PhyslibQuantumOptics.Counting.branch_nonneg.{u_2} {E : Type u_2} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [ClosedIciTopology E] (D J : E →L[ℂ] E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
  (hD : ∀ (t : ℝ), 0 ≤ t → ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ (NormedSpace.exp (↑t • D)) ρ)
  (hJ : ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ J ρ) {ρ : E} (hρ : 0 ≤ ρ) :
  0 ≤ (PhyslibQuantumOptics.Counting.branch D J n t) ρ
```

Hypotheses:

- `[CompleteSpace E]`
- `[IsOrderedAddMonoid E]`
- `[IsOrderedModule ℝ E]`
- `[ClosedIciTopology E]`
- `ht : 0 ≤ t`
- `hD : ∀ (t : ℝ), 0 ≤ t → ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ (NormedSpace.exp (↑t • D)) ρ`
- `hJ : ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ J ρ`
- `hρ : 0 ≤ ρ`

### `PhyslibQuantumOptics.Counting.branch_pos`

For a finite system every outcome sends a positive semidefinite input
to a positive semidefinite weighted state.

```lean
theorem PhyslibQuantumOptics.Counting.branch_pos.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D J : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
  (hD :
    ∀ (t : ℝ),
      0 ≤ t → ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → ((NormedSpace.exp (↑t • D)) ρ).PosSemidef)
  (hJ : ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → (J ρ).PosSemidef) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) : ((PhyslibQuantumOptics.Counting.branch D J n t) ρ).PosSemidef
```

Hypotheses:

- `ht : 0 ≤ t`
- `hD : ∀ (t : ℝ), 0 ≤ t → ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → ((NormedSpace.exp (↑t • D)) ρ).PosSemidef`
- `hJ : ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → (J ρ).PosSemidef`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumOptics.Counting.Window`

A count-indexed family of positive maps. Ignoring the record gives
the trace-preserving map `total`. The sum is in operator norm.

```lean
structure PhyslibQuantumOptics.Counting.Window.{u_2} (ι : Type u_2) [Fintype ι] [DecidableEq ι] : Type u_2
```

Definition:

```lean
structure Window (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- State weighted by the probability of the recorded count. -/
  out : ℕ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
  /-- Evolution when all outcomes are retained. -/
  total : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
  /-- Physical input gives a positive weighted state. -/
  positive : ∀ n {ρ}, ρ.PosSemidef → (out n ρ).PosSemidef
  /-- All branches together account for the full evolution. -/
  sum : HasSum out total
  /-- No probability is lost from the sum. -/
  trace : ∀ ρ, (total ρ).trace = ρ.trace
```

### `PhyslibQuantumOptics.Counting.window`

A count window from bounded generators. The no-count evolution
can include unobserved jumps, such as emissions missed by the detector.

```lean
def PhyslibQuantumOptics.Counting.window.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D J : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t)
  (hD :
    ∀ (t : ℝ),
      0 ≤ t → ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → ((NormedSpace.exp (↑t • D)) ρ).PosSemidef)
  (hJ : ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → (J ρ).PosSemidef)
  (htr : ∀ (ρ : Matrix ι ι ℂ), ((NormedSpace.exp (↑t • (D + J))) ρ).trace = ρ.trace) :
  PhyslibQuantumOptics.Counting.Window ι
```

Definition:

```lean
def window (D J : Op) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ t : ℝ, 0 ≤ t → ∀ {ρ : M}, ρ.PosSemidef → (exp ((t:ℂ) • D) ρ).PosSemidef)
    (hJ : ∀ {ρ : M}, ρ.PosSemidef → (J ρ).PosSemidef)
    (htr : ∀ ρ : M, (exp ((t:ℂ) • (D+J)) ρ).trace = ρ.trace) : Window ι where
  out n := branch D J n t
  total := exp ((t:ℂ) • (D+J))
  positive n := branch_pos D J n ht hD hJ
  sum := hasSum_branch D J ht
  trace := htr
```

### `PhyslibQuantumOptics.Counting.Window.prob`

Probability of n counts given a density matrix.

```lean
def PhyslibQuantumOptics.Counting.Window.prob.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : PhyslibQuantumOptics.Counting.Window ι) (ρ : Matrix ι ι ℂ) (n : ℕ) : ℝ
```

Definition:

```lean
def Window.prob (A : Window ι) (ρ : M) (n : ℕ) : ℝ := (A.out n ρ).trace.re
```

### `PhyslibQuantumOptics.Counting.Window.hasSum_out`

Ignoring the counts means summing the weighted states.

```lean
theorem PhyslibQuantumOptics.Counting.Window.hasSum_out.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : PhyslibQuantumOptics.Counting.Window ι) (ρ : Matrix ι ι ℂ) :
  HasSum (fun n => (A.out n) ρ) (A.total ρ)
```

### `PhyslibQuantumOptics.Counting.Window.hasSum_prob`

The record probabilities sum to the input weight, including
when the input is itself one outcome of a previous observation.

```lean
theorem PhyslibQuantumOptics.Counting.Window.hasSum_prob.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : PhyslibQuantumOptics.Counting.Window ι) (ρ : Matrix ι ι ℂ) : HasSum (A.prob ρ) ρ.trace.re
```

### `PhyslibQuantumOptics.Counting.joint`

The state after a window, an unobserved gap and a second window
is weighted by the probabilities of both outcomes in temporal order.

```lean
def PhyslibQuantumOptics.Counting.joint.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (n m : ℕ) : ℝ
```

Definition:

```lean
def joint (A B : Window ι) (gap : Op) (ρ : M) (n m : ℕ) : ℝ :=
  (B.out m (gap (A.out n ρ))).trace.re
```

### `PhyslibQuantumOptics.Counting.joint_first`

Summing over the later observation leaves the earlier probability.

```lean
theorem PhyslibQuantumOptics.Counting.joint_first.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace) (n : ℕ) :
  HasSum (PhyslibQuantumOptics.Counting.joint A B gap ρ n) (A.prob ρ n)
```

Hypotheses:

- `htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace`

### `PhyslibQuantumOptics.Counting.joint_second`

Summing over the earlier observation propagates the state through
the full first window and gap before counting in the second.

```lean
theorem PhyslibQuantumOptics.Counting.joint_second.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (m : ℕ) :
  HasSum (fun n => PhyslibQuantumOptics.Counting.joint A B gap ρ n m) (B.prob (gap (A.total ρ)) m)
```

### `PhyslibQuantumOptics.Counting.joint_of_reset`

If the gap replaces each input with its weight times the same
density matrix σ, the two count probabilities factorise.

```lean
theorem PhyslibQuantumOptics.Counting.joint_of_reset.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (σ : Matrix ι ι ℂ)
  (hreset : ∀ (τ : Matrix ι ι ℂ), gap τ = τ.trace • σ) (n m : ℕ) :
  PhyslibQuantumOptics.Counting.joint A B gap ρ n m = A.prob ρ n * B.prob σ m
```

Hypotheses:

- `hρ : ρ.PosSemidef`
- `hreset : ∀ (τ : Matrix ι ι ℂ), gap τ = τ.trace • σ`

### `PhyslibQuantumOptics.Counting.hasSum_rows`

Reassemble a nonnegative double sum from its rows.

```lean
theorem PhyslibQuantumOptics.Counting.hasSum_rows.{u_2, u_3} {α : Type u_2} {β : Type u_3} {f : α × β → ℝ}
  {g : α → ℝ} {s : ℝ} (hf : ∀ (x : α × β), 0 ≤ f x)
  (hrow : ∀ (n : α), HasSum (fun m => f (n, m)) (g n)) (hg : HasSum g s) : HasSum f s
```

Hypotheses:

- `hf : ∀ (x : α × β), 0 ≤ f x`
- `hrow : ∀ (n : α), HasSum (fun m => f (n, m)) (g n)`
- `hg : HasSum g s`

### `PhyslibQuantumOptics.Counting.joint_law`

Joint probabilities are nonnegative and sum to one over all pairs.
No independence between windows is assumed.

```lean
theorem PhyslibQuantumOptics.Counting.joint_law.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  {ρ : Matrix ι ι ℂ} (hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef)
  (htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace) (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
  (∀ (n m : ℕ), 0 ≤ PhyslibQuantumOptics.Counting.joint A B gap ρ n m) ∧
    HasSum (fun p => PhyslibQuantumOptics.Counting.joint A B gap ρ p.1 p.2) 1
```

Hypotheses:

- `hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef`
- `htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`

### `PhyslibQuantumOptics.Counting.joint_conditional`

Normalise the earlier weighted state only for an outcome with positive
probability. The later window uses this state after the gap.

```lean
theorem PhyslibQuantumOptics.Counting.joint_conditional.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) {n : ℕ} (hn : 0 < A.prob ρ n) (m : ℕ) :
  ((A.prob ρ n)⁻¹ • (A.out n) ρ).trace.re = 1 ∧
    PhyslibQuantumOptics.Counting.joint A B gap ρ n m / A.prob ρ n =
      B.prob (gap ((A.prob ρ n)⁻¹ • (A.out n) ρ)) m
```

Hypotheses:

- `hn : 0 < A.prob ρ n`

### `PhyslibQuantumOptics.Counting.joint_conditional_law`

Given a possible first observation, the normalised state entering the
gap is a density matrix and the later conditional probabilities sum to one.

```lean
theorem PhyslibQuantumOptics.Counting.joint_conditional_law.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  {ρ : Matrix ι ι ℂ} (hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef)
  (htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace) (hρ : ρ.PosSemidef) {n : ℕ}
  (hn : 0 < A.prob ρ n) :
  have σ := (A.prob ρ n)⁻¹ • (A.out n) ρ;
  σ.PosSemidef ∧
    σ.trace = 1 ∧
      (∀ (m : ℕ), 0 ≤ PhyslibQuantumOptics.Counting.joint A B gap ρ n m / A.prob ρ n) ∧
        HasSum (fun m => PhyslibQuantumOptics.Counting.joint A B gap ρ n m / A.prob ρ n) 1
```

Hypotheses:

- `hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef`
- `htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`
- `hn : 0 < A.prob ρ n`
