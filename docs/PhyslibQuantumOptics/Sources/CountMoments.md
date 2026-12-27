# A marked photon and the mean count

Module `PhyslibQuantumOptics.Sources.CountMoments`, source [`PhyslibQuantumOptics/Sources/CountMoments.lean`](../../../PhyslibQuantumOptics/Sources/CountMoments.lean).

## Overview

Marking any one photon in a record of n counts weights that record by n.
The state at the end of the window is then the integral of a single
registered jump between two unconditional evolutions. To see this, split
the records at their last specified jump. The records with at least
n + 1 jumps contribute one integral with exactly n subsequent counts.
Sum these integrals using the uniform bound on the count maps.

## Key results

* `hasDerivAt_branch_succ` gives the backward master equation for a
  specified positive count.
* `marked_add` distributes one mark between consecutive windows.
* `hasSum_marked` sums the weighted state for an arbitrary input.
* `stationary_mean` identifies the mean count as the rate times duration.

## Hypotheses

Both generators are fixed and bounded. The stationary calculation needs
trace preservation and a state fixed by the unconditional evolution.
The integral formula itself requires neither stationarity nor positivity.

### `PhyslibQuantumOptics.Counting.hasDerivAt_branch_succ`

Backward master equation. Extending the start of the record by a
short time either changes the input by D or consumes one of the counts.

```lean
theorem PhyslibQuantumOptics.Counting.hasDerivAt_branch_succ.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) (n : ℕ) (t : ℝ) :
  HasDerivAt (PhyslibQuantumOptics.Counting.branch D J (n + 1))
    (PhyslibQuantumOptics.Counting.branch D J n t * J +
      PhyslibQuantumOptics.Counting.branch D J (n + 1) t * D)
    t
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumOptics.Counting.marked`

Unnormalised output with one count marked in all possible ways.
The time variable u is measured backwards from the end of the record.

```lean
def PhyslibQuantumOptics.Counting.marked.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (D J : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E
```

Definition:

```lean
def marked (D J : Op) (t : ℝ) : Op :=
  ∫ u in (0 : ℝ)..t, exp ((u:ℂ) • (D+J)) * J * exp (((t-u:ℝ):ℂ) • (D+J))
```

### `PhyslibQuantumOptics.Counting.marked_add`

Split a record of duration t + s at time t. One mark belongs
to the earlier window or to the later one.

```lean
theorem PhyslibQuantumOptics.Counting.marked_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) (t s : ℝ) :
  PhyslibQuantumOptics.Counting.marked D J (t + s) =
    NormedSpace.exp (↑s • (D + J)) * PhyslibQuantumOptics.Counting.marked D J t +
      PhyslibQuantumOptics.Counting.marked D J s * NormedSpace.exp (↑t • (D + J))
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumOptics.Counting.hasSum_marked`

The mean output weighted by the count equals the integral with one
marked jump. The proof uses the uniform bound and a vanishing weighted
tail, without assuming the existence of a first moment.

```lean
theorem PhyslibQuantumOptics.Counting.hasSum_marked.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) :
  HasSum (fun n => n • PhyslibQuantumOptics.Counting.branch D J n t)
    (PhyslibQuantumOptics.Counting.marked D J t)
```

Hypotheses:

- `[CompleteSpace E]`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Counting.mean_count`

Mean count for an arbitrary initial state, retaining the dependence
of the bright rate on the dynamics during the window.

```lean
theorem PhyslibQuantumOptics.Counting.mean_count.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D J : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t)
  (htr :
    ∀ (u : ℝ), 0 ≤ u → ∀ (σ : Matrix ι ι ℂ), ((NormedSpace.exp (↑u • (D + J))) σ).trace = σ.trace)
  (ρ : Matrix ι ι ℂ) :
  HasSum (fun n => ((PhyslibQuantumOptics.Counting.branch D J n t) ρ).trace.re * ↑n)
    (∫ (u : ℝ) in 0..t, (J ((NormedSpace.exp (↑u • (D + J))) ρ)).trace.re)
```

Hypotheses:

- `ht : 0 ≤ t`
- `htr : ∀ (u : ℝ), 0 ≤ u → ∀ (σ : Matrix ι ι ℂ), ((NormedSpace.exp (↑u • (D + J))) σ).trace = σ.trace`

### `PhyslibQuantumOptics.Counting.stationary_mean`

Under stationary input the expected registered count is the
initial registration rate times the duration.

```lean
theorem PhyslibQuantumOptics.Counting.stationary_mean.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D J : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t)
  (htr :
    ∀ (u : ℝ), 0 ≤ u → ∀ (σ : Matrix ι ι ℂ), ((NormedSpace.exp (↑u • (D + J))) σ).trace = σ.trace)
  {ρ : Matrix ι ι ℂ} (hfix : ∀ (u : ℝ), 0 ≤ u → (NormedSpace.exp (↑u • (D + J))) ρ = ρ) :
  HasSum (fun n => ((PhyslibQuantumOptics.Counting.branch D J n t) ρ).trace.re * ↑n)
    ((J ρ).trace.re * t)
```

Hypotheses:

- `ht : 0 ≤ t`
- `htr : ∀ (u : ℝ), 0 ≤ u → ∀ (σ : Matrix ι ι ℂ), ((NormedSpace.exp (↑u • (D + J))) σ).trace = σ.trace`
- `hfix : ∀ (u : ℝ), 0 ≤ u → (NormedSpace.exp (↑u • (D + J))) ρ = ρ`
