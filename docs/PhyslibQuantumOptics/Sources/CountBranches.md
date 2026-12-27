# Evolution resolved by the number of registered photons

Module `PhyslibQuantumOptics.Sources.CountBranches`, source [`PhyslibQuantumOptics/Sources/CountBranches.lean`](../../../PhyslibQuantumOptics/Sources/CountBranches.lean).

## Overview

Consider a bounded master equation generator `D + J`, where `J` is the gain
from one registered event and `D` evolves the unnormalised state while no
event is registered. In particular `D` may include unobserved jumps.

The state weighted by the probability of exactly n counts is a linear
map of the input. For n positive, integrate over the time of the first
count and continue with one fewer count. A factorial bound on the
operator norms proves convergence. Applying the same estimate to the
remainder identifies the sum with the unconditional evolution.

## Key results

* `branch_zero` and `branch_succ` describe the count maps.
* `hasSum_branch` recovers the full propagator in operator norm.
* `branch_add` splits a count between two adjacent windows.

## Hypotheses

The two operators are fixed and bounded on a complex Banach space.
The sum theorem uses forward time. The probability interpretation
also needs positivity and trace preservation, treated in `JointWindows`.

### `PhyslibQuantumOptics.Counting.branch`

Unnormalised evolution with precisely n registered events in time t.
The no-count generator is D and J inserts one registered event.

```lean
def PhyslibQuantumOptics.Counting.branch.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (D J : E →L[ℂ] E) (n : ℕ) (t : ℝ) : E →L[ℂ] E
```

Definition:

```lean
def branch (D J : Op) (n : ℕ) (t : ℝ) : Op := layers D J D n t
```

### `PhyslibQuantumOptics.Counting.branch_zero`

Without a count only the no-count generator acts.

```lean
theorem PhyslibQuantumOptics.Counting.branch_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (D J : E →L[ℂ] E) (t : ℝ) :
  PhyslibQuantumOptics.Counting.branch D J 0 t = NormedSpace.exp (↑t • D)
```

### `PhyslibQuantumOptics.Counting.branch_succ`

Integrate over the first count and count again for the remaining time.

```lean
theorem PhyslibQuantumOptics.Counting.branch_succ.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (D J : E →L[ℂ] E) (n : ℕ) (t : ℝ) :
  PhyslibQuantumOptics.Counting.branch D J (n + 1) t =
    ∫ (u : ℝ) in 0..t,
      PhyslibQuantumOptics.Counting.branch D J n (t - u) * (J * NormedSpace.exp (↑u • D))
```

### `PhyslibQuantumOptics.Counting.continuous_branch`

Each count map is continuous in the window length in operator norm.

```lean
theorem PhyslibQuantumOptics.Counting.continuous_branch.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) (n : ℕ) :
  Continuous (PhyslibQuantumOptics.Counting.branch D J n)
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibQuantumOptics.Counting.hasSum_branch`

Summing over all counts gives the evolution with the full generator.
This is convergence of the maps themselves in operator norm.

```lean
theorem PhyslibQuantumOptics.Counting.hasSum_branch.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) :
  HasSum (fun n => PhyslibQuantumOptics.Counting.branch D J n t) (NormedSpace.exp (↑t • (D + J)))
```

Hypotheses:

- `[CompleteSpace E]`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Counting.branch_majorant`

A bound summable over all counts, uniform on any finite time interval.

```lean
theorem PhyslibQuantumOptics.Counting.branch_majorant.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) {T : ℝ} (hT : 0 ≤ T) :
  ∃ b,
    Summable b ∧ ∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, ‖PhyslibQuantumOptics.Counting.branch D J n t‖ ≤ b n
```

Hypotheses:

- `[CompleteSpace E]`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Counting.weighted_summable`

Both the individual branches and the unobserved tail remain summable
in operator norm after multiplication by the count at the cutoff.

```lean
theorem PhyslibQuantumOptics.Counting.weighted_summable.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) :
  (Summable fun n => n • PhyslibQuantumOptics.Counting.branch D J n t) ∧
    Summable fun n =>
      n •
        (NormedSpace.exp (↑t • (D + J)) -
          ∑ k ∈ Finset.range n, PhyslibQuantumOptics.Counting.branch D J k t)
```

Hypotheses:

- `[CompleteSpace E]`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Counting.branch_add`

A fixed total n is partitioned over the earlier interval s and later
interval t. Keep the conditional state at the boundary when multiplying
the maps, even when the input is stationary.

```lean
theorem PhyslibQuantumOptics.Counting.branch_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (D J : E →L[ℂ] E) (n : ℕ) (s t : ℝ) :
  PhyslibQuantumOptics.Counting.branch D J n (s + t) =
    ∑ k ∈ Finset.range (n + 1),
      PhyslibQuantumOptics.Counting.branch D J (n - k) t *
        PhyslibQuantumOptics.Counting.branch D J k s
```

Hypotheses:

- `[CompleteSpace E]`
