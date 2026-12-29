# A non-paralysable photon counter across two gates

Module `PhyslibQuantumOptics.Sources.DeadTime`, source [`PhyslibQuantumOptics/Sources/DeadTime.lean`](../../../PhyslibQuantumOptics/Sources/DeadTime.lean).

## Overview

The input consists of time tags for all candidate clicks after loss and
addition of background. An accepted click disables the counter for a fixed
time. A rejected click leaves the recovery time unchanged. The counter
starts live at time zero and recovers during the gap. Nothing in the gap
can trigger it. Times in both lists use the same clock.

## Key results

* `residual_counts` passes the remaining dead time into the second gate.
* `counts_empty_iff` preserves the event of two empty gates, even though
  the individual count laws can change.
* `Refinement.zero` recovers the entire joint distribution at zero dead time.
* `Refinement.empty` transfers any bound on the two-empty probability.
* `Refinement.pattern` transfers all four occupancy probabilities when
  the gap is at least the dead time.
* `Refinement.risk_bound` controls the change of any count decision by
  the probability of close candidates.
* `induced_dependence` gives a counterexample to independent thinning.

## Hypotheses

Any finite chronological list per gate is allowed, including simultaneous
tags. At the recovery instant the counter is live. A joint count distribution
does not specify the times of arrivals. The law on timed records is an
additional input. There are no afterpulses or triggers between gates.

### `PhyslibQuantumOptics.Detector.DeadTime.scan`

Number of accepted tags and first time the detector is live after processing
the list. The initial recovery time is r and the duration is max τ 0.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.scan (τ : ℝ) : ℝ → List ℝ → ℕ × ℝ
```

Definition:

```lean
def scan (τ : ℝ) : ℝ → List ℝ → ℕ × ℝ
  | r, [] => (0, r)
  | r, t :: ts =>
    if r ≤ t then
      let rest := scan τ (t + max τ 0) ts
      (rest.1 + 1, rest.2)
    else scan τ r ts
```

### `PhyslibQuantumOptics.Detector.DeadTime.counts`

Starting live, process the gates in order with no intervening triggers.
The source can keep evolving during the gap.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.counts (τ : ℝ) (xs ys : List ℝ) : ℕ × ℕ
```

Definition:

```lean
def counts (τ : ℝ) (xs ys : List ℝ) : ℕ × ℕ :=
  let first := scan τ 0 xs
  (first.1, (scan τ first.2 ys).1)
```

### `PhyslibQuantumOptics.Detector.DeadTime.scan_append`

Cutting the stream at a gate boundary and carrying the recovery time
has the same effect as a single pass.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.scan_append (τ r : ℝ) (xs ys : List ℝ) :
  PhyslibQuantumOptics.Detector.DeadTime.scan τ r (xs ++ ys) =
    have first := PhyslibQuantumOptics.Detector.DeadTime.scan τ r xs;
    have last := PhyslibQuantumOptics.Detector.DeadTime.scan τ first.2 ys;
    (first.1 + last.1, last.2)
```

### `PhyslibQuantumOptics.Detector.DeadTime.scan_le`

Every accepted click consumes a distinct candidate.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.scan_le (τ r : ℝ) (xs : List ℝ) :
  (PhyslibQuantumOptics.Detector.DeadTime.scan τ r xs).1 ≤ xs.length
```

### `PhyslibQuantumOptics.Detector.DeadTime.residual`

Time until recovery at the start s of the second gate.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.residual (τ s : ℝ) (xs : List ℝ) : ℝ
```

Definition:

```lean
def residual (τ s : ℝ) (xs : List ℝ) : ℝ :=
  max ((scan τ 0 xs).2 - s) 0
```

### `PhyslibQuantumOptics.Detector.DeadTime.residual_counts`

The sole state carried by the electronics from the first gate to the
second is the remaining recovery time. Express the later tags relative to s.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.residual_counts (τ s : ℝ) (xs ys : List ℝ)
  (hy : ∀ t ∈ ys, s ≤ t) :
  (PhyslibQuantumOptics.Detector.DeadTime.counts τ xs ys).2 =
    (PhyslibQuantumOptics.Detector.DeadTime.scan τ
        (PhyslibQuantumOptics.Detector.DeadTime.residual τ s xs) (List.map (fun t => t - s) ys)).1
```

Hypotheses:

- `hy : ∀ t ∈ ys, s ≤ t`

### `PhyslibQuantumOptics.Detector.DeadTime.recovered`

If the gap from the end T of the first gate to the start s of the
second covers the dead time, the detector starts the second gate live.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.recovered {τ s T : ℝ} {xs : List ℝ} (hT : 0 ≤ T)
  (hx : ∀ t ∈ xs, t ≤ T) (hg : T + max τ 0 ≤ s) :
  PhyslibQuantumOptics.Detector.DeadTime.residual τ s xs = 0
```

Hypotheses:

- `hT : 0 ≤ T`
- `hx : ∀ t ∈ xs, t ≤ T`
- `hg : T + max τ 0 ≤ s`

### `PhyslibQuantumOptics.Detector.DeadTime.counts_empty_iff`

A live detector registers the first candidate, so a completely quiet
pair is equivalent to no candidates in either gate.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.counts_empty_iff (τ : ℝ) {xs ys : List ℝ}
  (hx : ∀ t ∈ xs, 0 ≤ t) (hy : ∀ t ∈ ys, 0 ≤ t) :
  PhyslibQuantumOptics.Detector.DeadTime.counts τ xs ys = (0, 0) ↔ (xs.length, ys.length) = (0, 0)
```

Hypotheses:

- `hx : ∀ t ∈ xs, 0 ≤ t`
- `hy : ∀ t ∈ ys, 0 ≤ t`

### `PhyslibQuantumOptics.Detector.DeadTime.counts_eq_iff`

A loss occurs precisely when two candidates are closer together than
the dead time. The test includes pairs straddling the two gates.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.counts_eq_iff (τ : ℝ) {xs ys : List ℝ}
  (h : ∀ t ∈ xs ++ ys, 0 ≤ t) :
  PhyslibQuantumOptics.Detector.DeadTime.counts τ xs ys = (xs.length, ys.length) ↔
    List.Pairwise (fun t u => t + max τ 0 ≤ u) (xs ++ ys)
```

Hypotheses:

- `h : ∀ t ∈ xs ++ ys, 0 ≤ t`

### `PhyslibQuantumOptics.Detector.DeadTime.counts_zero`

At zero dead time every candidate in the two chronological lists
is recorded, including ties.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.counts_zero {xs ys : List ℝ} (h : ∀ t ∈ xs ++ ys, 0 ≤ t)
  (ho : List.Pairwise (fun x1 x2 => x1 ≤ x2) (xs ++ ys)) :
  PhyslibQuantumOptics.Detector.DeadTime.counts 0 xs ys = (xs.length, ys.length)
```

Hypotheses:

- `h : ∀ t ∈ xs ++ ys, 0 ≤ t`
- `ho : List.Pairwise (fun x1 x2 => x1 ≤ x2) (xs ++ ys)`

### `PhyslibQuantumOptics.Detector.DeadTime.occupancy`

Keep each gate's occupancy while discarding the precise multiplicity.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.occupancy (p : ℕ × ℕ) : Bool × Bool
```

Definition:

```lean
def occupancy (p : ℕ × ℕ) : Bool × Bool := (p.1 != 0, p.2 != 0)
```

### `PhyslibQuantumOptics.Detector.DeadTime.occupancy_counts`

If the gap covers the dead time then the entire two-bit occupancy
pattern survives. Within each gate as many as all but one click can be lost.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.occupancy_counts {τ T s : ℝ} {xs ys : List ℝ} (hT : 0 ≤ T)
  (hg : T + max τ 0 ≤ s) (hx : ∀ t ∈ xs, 0 ≤ t) (he : ∀ t ∈ xs, t ≤ T) (hl : ∀ t ∈ ys, s ≤ t) :
  PhyslibQuantumOptics.Detector.DeadTime.occupancy
      (PhyslibQuantumOptics.Detector.DeadTime.counts τ xs ys) =
    PhyslibQuantumOptics.Detector.DeadTime.occupancy (xs.length, ys.length)
```

Hypotheses:

- `hT : 0 ≤ T`
- `hg : T + max τ 0 ≤ s`
- `hx : ∀ t ∈ xs, 0 ≤ t`
- `he : ∀ t ∈ xs, t ≤ T`
- `hl : ∀ t ∈ ys, s ≤ t`

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement`

A timed refinement of a candidate count table P. A sample may contain
continuous arrival times and hidden source information. Require measurable
count events for the counter at each dead time.

```lean
structure PhyslibQuantumOptics.Detector.DeadTime.Refinement (P : ℕ → ℕ → ℝ) : Type 1
```

Definition:

```lean
structure Refinement (P : ℕ → ℕ → ℝ) where
  /-- Complete sample, including all the time tags. -/
  (Ω : Type)
  /-- Measurable events of the timing model. -/
  [mSpace : MeasurableSpace Ω]
  /-- Joint source and detector input law. -/
  (μ : Measure Ω)
  /-- One unit of probability. -/
  [unitMass : IsProbabilityMeasure μ]
  /-- Candidates in the first gate. -/
  early : Ω → List ℝ
  /-- Candidates in the second gate on the same clock. -/
  late : Ω → List ℝ
  /-- Recording starts at time zero. -/
  start : ∀ a, ∀ t ∈ early a ++ late a, 0 ≤ t
  /-- The first gate precedes the second and each list is chronological. -/
  ordered : ∀ a, (early a ++ late a).Pairwise (· ≤ ·)
  /-- All output count events are measurable. -/
  observable : ∀ τ p, MeasurableSet {a | counts τ (early a) (late a) = p}
  /-- Marginalising the time tags gives exactly the input table. -/
  candidate : ∀ n m, μ.real {a | ((early a).length, (late a).length) = (n, m)} = P n m
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.law`

The actual joint count law, retaining the dependence induced by recovery.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.Refinement.law {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) (n m : ℕ) : ℝ
```

Definition:

```lean
def law (τ : ℝ) (n m : ℕ) : ℝ :=
  D.μ.real {a | counts τ (D.early a) (D.late a) = (n, m)}
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.nonneg`

The output point probabilities are nonnegative.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.nonneg {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) (n m : ℕ) : 0 ≤ D.law τ n m
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.total`

No truncation or factorisation of the input law is needed to normalise
the output distribution.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.total {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) :
  HasSum (fun p => D.law τ p.1 p.2) 1
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.zero`

Removing dead time recovers the entire input table, without changing
the gap dynamics of the source.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.zero {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) : D.law 0 = P
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.empty`

Both gates are empty exactly as often as before the dead time was
introduced. The detector must start each pair live and see no gap triggers.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.empty {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) : D.law τ 0 0 = P 0 0
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.crowding`

Probability of at least one pair of candidates closer than the
dead time. By `counts_eq_iff` this is the probability of losing any count.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.Refinement.crowding {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) : ℝ
```

Definition:

```lean
def crowding (τ : ℝ) : ℝ :=
  D.μ.real {a | ¬ (D.early a ++ D.late a).Pairwise (fun t u => t + max τ 0 ≤ u)}
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.region`

The probability of the decision region S is the sum over exactly those
entries of the full table.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.region {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) (S : Set (ℕ × ℕ)) :
  ∑' (p : ↑S), D.law τ (↑p).1 (↑p).2 =
    D.μ.real {a | PhyslibQuantumOptics.Detector.DeadTime.counts τ (D.early a) (D.late a) ∈ S}
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.pattern`

The whole four-outcome occupancy law is unchanged if the gate
separation covers the dead time. This includes both empty marginals
and places no restriction on the source's memory.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.pattern {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) {τ T s : ℝ} (hT : 0 ≤ T)
  (hg : T + max τ 0 ≤ s) (he : ∀ (a : D.Ω), ∀ t ∈ D.early a, t ≤ T)
  (hl : ∀ (a : D.Ω), ∀ t ∈ D.late a, s ≤ t) (b : Bool × Bool) :
  ∑' (p : ↑{p | PhyslibQuantumOptics.Detector.DeadTime.occupancy p = b}), D.law τ (↑p).1 (↑p).2 =
    ∑' (p : ↑{p | PhyslibQuantumOptics.Detector.DeadTime.occupancy p = b}), P (↑p).1 (↑p).2
```

Hypotheses:

- `hT : 0 ≤ T`
- `hg : T + max τ 0 ≤ s`
- `he : ∀ (a : D.Ω), ∀ t ∈ D.early a, t ≤ T`
- `hl : ∀ (a : D.Ω), ∀ t ∈ D.late a, s ≤ t`

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.measurable_crowding`

The event used in `crowding` is measurable: its complement says the
counter with dead time and the one without it have identical counts.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.measurable_crowding {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) :
  MeasurableSet {a | ¬List.Pairwise (fun t u => t + max τ 0 ≤ u) (D.early a ++ D.late a)}
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.risk_bound`

Uniform bound on the change in probability of any count-pair decision
region. The two laws use the same timed input. A numerical application
requires a bound on close pairs from that timing model.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.Refinement.risk_bound {P : ℕ → ℕ → ℝ}
  (D : PhyslibQuantumOptics.Detector.DeadTime.Refinement P) (τ : ℝ) (S : Set (ℕ × ℕ)) :
  |∑' (p : ↑S), D.law τ (↑p).1 (↑p).2 - ∑' (p : ↑S), P (↑p).1 (↑p).2| ≤ D.crowding τ
```

### `PhyslibQuantumOptics.Detector.DeadTime.Refinement.bunched`

A witness for every normalised count table. Put all first-gate
candidates at time one and all second-gate candidates at time two.
This is an example of a timing law, without any assumption of Poisson
arrival times or of continuous emission by an atom.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.Refinement.bunched {P : ℕ → ℕ → ℝ}
  (hp : ∀ (n m : ℕ), 0 ≤ P n m) (hs : HasSum (fun p => P p.1 p.2) 1) :
  PhyslibQuantumOptics.Detector.DeadTime.Refinement P
```

Definition:

```lean
def bunched (hp : ∀ n m, 0 ≤ P n m)
    (hs : HasSum (fun p : ℕ × ℕ => P p.1 p.2) 1) : Refinement P := by
  let weights : PMF (ℕ × ℕ) :=
    ⟨fun p => ENNReal.ofReal (P p.1 p.2), by
      have h := ENNReal.ofReal_tsum_of_nonneg (fun p : ℕ × ℕ => hp p.1 p.2) hs.summable
      rw [hs.tsum_eq, ENNReal.ofReal_one] at h
      exact CompleteLattice.summable.hasSum_iff.mpr h.symm⟩
  refine { Ω := ℕ × ℕ
           μ := weights.toMeasure
           early := fun p => List.replicate p.1 1
           late := fun p => List.replicate p.2 2
           start := ?_
           ordered := ?_
           observable := fun _ _ => MeasurableSet.of_discrete
           candidate := ?_ }
  · intro p t ht
    simp only [List.mem_append, List.mem_replicate] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  · intro p
    simp only [List.pairwise_append, List.pairwise_replicate, le_refl, or_true,
      true_and, List.mem_replicate]
    rintro a ⟨_, rfl⟩ b ⟨_, rfl⟩
    norm_num
  · intro n m
    simp only [List.length_replicate, Prod.mk.eta]
    change weights.toMeasure.real {(n,m)} = _
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp n m)
```

### `PhyslibQuantumOptics.Detector.DeadTime.matched_silence`

The two calibrated fluorescence sources keep the same separation
in silence probability under arbitrary dead times. The original means
of 27/10 are recovered at zero dead time only in this statement.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.matched_silence {Ω : ℝ} (hΩ : Ω ^ 2 = 25 / 12)
  (A :
    PhyslibQuantumOptics.Detector.DeadTime.Refinement
      (PhyslibQuantumOptics.Detector.ordinary (-1 / 2)))
  (B : PhyslibQuantumOptics.Detector.DeadTime.Refinement (PhyslibQuantumOptics.Detector.shelved Ω))
  (τ : ℝ) :
  PhyslibQuantumOptics.Detector.PairMeans (A.law 0) (27 / 10) (27 / 10) ∧
    PhyslibQuantumOptics.Detector.PairMeans (B.law 0) (27 / 10) (27 / 10) ∧
      A.law τ 0 0 < 13 / 1000 ∧ 513 / 5000 < B.law τ 0 0
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`

### `PhyslibQuantumOptics.Detector.DeadTime.twoPulses`

One possible click in each gate, at times 1 and 2. The two clicks
reach the electronics independently with probabilities p and q.
Weight the accepted counts by z and w to form the bivariate generating
polynomial.

```lean
def PhyslibQuantumOptics.Detector.DeadTime.twoPulses (τ p q z w : ℝ) : ℝ
```

Definition:

```lean
def twoPulses (τ p q z w : ℝ) : ℝ :=
  let term := fun xs ys => z ^ (counts τ xs ys).1 * w ^ (counts τ xs ys).2
  (1 - p) * (1 - q) * term [] [] + p * (1 - q) * term [1] [] +
    (1 - p) * q * term [] [2] + p * q * term [1] [2]
```

### `PhyslibQuantumOptics.Detector.DeadTime.separate_pulses`

Waiting the full dead time restores the product of the two Bernoulli
generating functions for these independent pulses. Equality of the pulse
spacing and the dead time suffices.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.separate_pulses {τ : ℝ} (hτ : τ ≤ 1) (p q z w : ℝ) :
  PhyslibQuantumOptics.Detector.DeadTime.twoPulses τ p q z w = (1 - p + p * z) * (1 - q + q * w)
```

Hypotheses:

- `hτ : τ ≤ 1`

### `PhyslibQuantumOptics.Detector.DeadTime.blocked_pulses`

With recovery longer than the spacing, a first detection blocks
the second. The second count has mean (1−p)q.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.blocked_pulses {τ : ℝ} (hτ : 1 < τ) (p q z w : ℝ) :
  PhyslibQuantumOptics.Detector.DeadTime.twoPulses τ p q z w = (1 - p) * (1 - q + q * w) + p * z
```

Hypotheses:

- `hτ : 1 < τ`

### `PhyslibQuantumOptics.Detector.DeadTime.induced_dependence`

Two independent inputs with nontrivial first probability and positive
second probability yield strictly fewer empty pairs than the product of
the measured empty marginals. Independent thinning of these inputs, even
with separate fixed efficiencies for each gate, would preserve independence.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.induced_dependence {τ p q : ℝ} (hτ : 1 < τ)
  (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioc 0 1) :
  PhyslibQuantumOptics.Detector.DeadTime.twoPulses τ p q 0 1 *
          PhyslibQuantumOptics.Detector.DeadTime.twoPulses τ p q 1 0 -
        PhyslibQuantumOptics.Detector.DeadTime.twoPulses τ p q 0 0 =
      p * (1 - p) * q ∧
    0 < p * (1 - p) * q
```

Hypotheses:

- `hτ : 1 < τ`
- `hp : p ∈ Set.Ioo 0 1`
- `hq : q ∈ Set.Ioc 0 1`

### `PhyslibQuantumOptics.Detector.DeadTime.rejected_does_not_extend`

At dead time two the candidate at time two is lost. It cannot
extend the recovery time of three, even when the gate changes.

```lean
theorem PhyslibQuantumOptics.Detector.DeadTime.rejected_does_not_extend :
  PhyslibQuantumOptics.Detector.DeadTime.counts 2 [1, 2] [3] = (1, 1) ∧
    PhyslibQuantumOptics.Detector.DeadTime.counts 2 [1] [2] = (1, 0)
```
