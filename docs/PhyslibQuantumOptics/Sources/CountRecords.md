# Any finite sequence of photon-count windows

Module `PhyslibQuantumOptics.Sources.CountRecords`, source [`PhyslibQuantumOptics/Sources/CountRecords.lean`](../../../PhyslibQuantumOptics/Sources/CountRecords.lean).

## Overview

A complete record assigns a natural count to every window. Pass its
unnormalised state through each following gap before using it as the
input of the next window. The final gap has no effect on the probability.

## Key results

* `record_nonneg` and `record_law` give a probability law on all
  records, with no truncation of the possible counts.
* `record_first` ignores all windows after the first. In the other
  direction `record_tail` keeps the entire record after the first count.
* `record_pair` recovers the two-window measurement.
* `record_middle` merges the gaps around an ignored observation.

## Hypotheses

The initial state is positive and has trace one. Each window is a
count-indexed positive measurement. Each gap is a positive trace-preserving
map. All window and gap maps are specified in advance.

### `PhyslibQuantumOptics.Counting.record`

Joint weight of a finite count record x, starting from ρ.
Gap i comes after counting window i.

```lean
def PhyslibQuantumOptics.Counting.record.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (k : ℕ) :
  (Fin k → PhyslibQuantumOptics.Counting.Window ι) →
    (Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) → Matrix ι ι ℂ → (Fin k → ℕ) → ℝ
```

Definition:

```lean
def record : (k : ℕ) → (Fin k → Window ι) → (Fin k → Op) → M → (Fin k → ℕ) → ℝ
  | 0, _, _, ρ, _ => ρ.trace.re
  | k+1, A, G, ρ, x => record k (fun i => A i.succ) (fun i => G i.succ)
      (G 0 ((A 0).out (x 0) ρ)) (fun i => x i.succ)
```

### `PhyslibQuantumOptics.Counting.record_nonneg`

Nonnegative weight of every possible record.

```lean
theorem PhyslibQuantumOptics.Counting.record_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin k → PhyslibQuantumOptics.Counting.Window ι) (G : Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) (x : Fin k → ℕ) : 0 ≤ PhyslibQuantumOptics.Counting.record k A G ρ x
```

Hypotheses:

- `hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumOptics.Counting.hasSum_record`

The weights of all complete records sum to the initial weight,
including when the input itself is conditional on earlier counts.

```lean
theorem PhyslibQuantumOptics.Counting.hasSum_record.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin k → PhyslibQuantumOptics.Counting.Window ι) (G : Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef)
  (htr : ∀ (i : Fin k) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) : HasSum (PhyslibQuantumOptics.Counting.record k A G ρ) ρ.trace.re
```

Hypotheses:

- `hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef`
- `htr : ∀ (i : Fin k) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumOptics.Counting.record_law`

The full array of recorded counts has a normalised probability
distribution for each positive trace-one input.

```lean
theorem PhyslibQuantumOptics.Counting.record_law.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin k → PhyslibQuantumOptics.Counting.Window ι) (G : Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef)
  (htr : ∀ (i : Fin k) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
  (∀ (x : Fin k → ℕ), 0 ≤ PhyslibQuantumOptics.Counting.record k A G ρ x) ∧
    HasSum (PhyslibQuantumOptics.Counting.record k A G ρ) 1
```

Hypotheses:

- `hp : ∀ (i : Fin k) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef`
- `htr : ∀ (i : Fin k) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`

### `PhyslibQuantumOptics.Counting.record_first`

Summing all continuations recovers the first observation.

```lean
theorem PhyslibQuantumOptics.Counting.record_first.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin (k + 1) → PhyslibQuantumOptics.Counting.Window ι)
  (G : Fin (k + 1) → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (hp : ∀ (i : Fin (k + 1)) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef)
  (htr : ∀ (i : Fin (k + 1)) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace) {ρ : Matrix ι ι ℂ}
  (hρ : ρ.PosSemidef) (n : ℕ) :
  HasSum (fun x => PhyslibQuantumOptics.Counting.record (k + 1) A G ρ (Fin.cons n x))
    ((A 0).prob ρ n)
```

Hypotheses:

- `hp : ∀ (i : Fin (k + 1)) {σ : Matrix ι ι ℂ}, σ.PosSemidef → ((G i) σ).PosSemidef`
- `htr : ∀ (i : Fin (k + 1)) (σ : Matrix ι ι ℂ), ((G i) σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumOptics.Counting.recordMap`

The weighted state after all outcomes, including the final gap.
It can be passed directly into another sequence of observations.

```lean
def PhyslibQuantumOptics.Counting.recordMap.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (k : ℕ) :
  (Fin k → PhyslibQuantumOptics.Counting.Window ι) →
    (Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) → (Fin k → ℕ) → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def recordMap : (k : ℕ) → (Fin k → Window ι) → (Fin k → Op) → (Fin k → ℕ) → Op
  | 0, _, _, _ => 1
  | k+1, A, G, x => recordMap k (fun i => A i.succ) (fun i => G i.succ)
      (fun i => x i.succ) * (G 0 * (A 0).out (x 0))
```

### `PhyslibQuantumOptics.Counting.record_trace`

The probability of a record is the real trace of its weighted state.

```lean
theorem PhyslibQuantumOptics.Counting.record_trace.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin k → PhyslibQuantumOptics.Counting.Window ι) (G : Fin k → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (x : Fin k → ℕ) :
  PhyslibQuantumOptics.Counting.record k A G ρ x =
    ((PhyslibQuantumOptics.Counting.recordMap k A G x) ρ).trace.re
```

### `PhyslibQuantumOptics.Counting.record_tail`

Sum over the first count while keeping every later outcome fixed.
The remaining record starts from the unconditional state after the first gap.

```lean
theorem PhyslibQuantumOptics.Counting.record_tail.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {k : ℕ}
  (A : Fin (k + 1) → PhyslibQuantumOptics.Counting.Window ι)
  (G : Fin (k + 1) → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (x : Fin k → ℕ) :
  HasSum (fun n => PhyslibQuantumOptics.Counting.record (k + 1) A G ρ (Fin.cons n x))
    (PhyslibQuantumOptics.Counting.record k (fun i => A i.succ) (fun i => G i.succ)
      ((G 0) ((A 0).total ρ)) x)
```

### `PhyslibQuantumOptics.Counting.record_pair`

The record construction with two windows and one internal gap agrees
with the pair distribution. Take the final gap to be the identity.

```lean
theorem PhyslibQuantumOptics.Counting.record_pair.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : PhyslibQuantumOptics.Counting.Window ι) (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (n m : ℕ) :
  PhyslibQuantumOptics.Counting.record 2 ![A, B] ![gap, 1] ρ ![n, m] =
    PhyslibQuantumOptics.Counting.joint A B gap ρ n m
```

### `PhyslibQuantumOptics.Counting.record_middle`

Ignoring the count in the middle of three records replaces its
measurement by the full evolution between the two gaps.

```lean
theorem PhyslibQuantumOptics.Counting.record_middle.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B C : PhyslibQuantumOptics.Counting.Window ι) (G H : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) (n m : ℕ) :
  HasSum (fun j => PhyslibQuantumOptics.Counting.record 3 ![A, B, C] ![G, H, 1] ρ ![n, j, m])
    (PhyslibQuantumOptics.Counting.joint A C (H * B.total * G) ρ n m)
```
