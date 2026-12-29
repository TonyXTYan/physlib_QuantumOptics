/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.MatchedRecords
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# A non-paralysable photon counter across two gates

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
-/

namespace PhyslibQuantumOptics.Detector.DeadTime

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Number of accepted tags and first time the detector is live after processing
the list. The initial recovery time is r and the duration is max τ 0. -/
def scan (τ : ℝ) : ℝ → List ℝ → ℕ × ℝ
  | r, [] => (0, r)
  | r, t :: ts =>
    if r ≤ t then
      let rest := scan τ (t + max τ 0) ts
      (rest.1 + 1, rest.2)
    else scan τ r ts

/-- Starting live, process the gates in order with no intervening triggers.
The source can keep evolving during the gap. -/
def counts (τ : ℝ) (xs ys : List ℝ) : ℕ × ℕ :=
  let first := scan τ 0 xs
  (first.1, (scan τ first.2 ys).1)

/-- Cutting the stream at a gate boundary and carrying the recovery time
has the same effect as a single pass. -/
theorem scan_append (τ r : ℝ) (xs ys : List ℝ) :
    scan τ r (xs ++ ys) =
      let first := scan τ r xs
      let last := scan τ first.2 ys
      (first.1 + last.1, last.2) := by
  induction xs generalizing r with
  | nil => simp [scan]
  | cons t ts ih =>
    by_cases h : r ≤ t
    · simp only [List.cons_append, scan, ite_eq_left h, ih, Nat.add_right_comm]
    · simpa only [List.cons_append, scan, ite_eq_right h] using ih r

/-- Every accepted click consumes a distinct candidate. -/
theorem scan_le (τ r : ℝ) (xs : List ℝ) : (scan τ r xs).1 ≤ xs.length := by
  induction xs generalizing r with
  | nil => exact le_rfl
  | cons t ts ih =>
    by_cases h : r ≤ t
    · simpa only [scan, ite_eq_left h, List.length_cons] using
        Nat.succ_le_succ (ih (t + max τ 0))
    · simpa only [scan, ite_eq_right h, List.length_cons] using (ih r).trans (Nat.le_succ _)

/-- Time until recovery at the start s of the second gate. -/
def residual (τ s : ℝ) (xs : List ℝ) : ℝ :=
  max ((scan τ 0 xs).2 - s) 0

private theorem shift_count (τ r s : ℝ) (ys : List ℝ) (hy : ∀ t ∈ ys, s ≤ t) :
    (scan τ r ys).1 =
      (scan τ (max (r - s) 0) (ys.map (fun t => t - s))).1 := by
  induction ys generalizing r with
  | nil => rfl
  | cons t ts ih =>
    have ht := hy t (by simp)
    have hs : ∀ u ∈ ts, s ≤ u := fun u hu => hy u (by simp [hu])
    have h : max (r - s) 0 ≤ t - s ↔ r ≤ t := by
      rw [max_le_iff, sub_le_sub_iff_right, and_iff_left (sub_nonneg.mpr ht)]
    simp only [List.map_cons, scan, h]
    split
    · have e : max (t + max τ 0 - s) 0 = t - s + max τ 0 := by
        rw [max_eq_left (by linarith [le_max_right τ 0])]
        ring
      simpa only [e] using congrArg Nat.succ (ih (t + max τ 0) hs)
    · exact ih r hs

/-- The sole state carried by the electronics from the first gate to the
second is the remaining recovery time. Express the later tags relative to s. -/
theorem residual_counts (τ s : ℝ) (xs ys : List ℝ) (hy : ∀ t ∈ ys, s ≤ t) :
    (counts τ xs ys).2 =
      (scan τ (residual τ s xs) (ys.map (fun t => t - s))).1 :=
  shift_count τ _ s ys hy

private theorem ready_le (τ r T : ℝ) (xs : List ℝ) (hr : r ≤ T + max τ 0)
    (hx : ∀ t ∈ xs, t ≤ T) : (scan τ r xs).2 ≤ T + max τ 0 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons t ts ih =>
    have hs : ∀ u ∈ ts, u ≤ T := fun u hu => hx u (by simp [hu])
    rw [scan]
    split
    · exact ih _ (add_le_add_left (hx t (by simp)) _) hs
    · exact ih _ hr hs

/-- If the gap from the end T of the first gate to the start s of the
second covers the dead time, the detector starts the second gate live. -/
theorem recovered {τ s T : ℝ} {xs : List ℝ}
    (hT : 0 ≤ T) (hx : ∀ t ∈ xs, t ≤ T) (hg : T + max τ 0 ≤ s) :
    residual τ s xs = 0 := by
  have h := ready_le τ 0 T xs (add_nonneg hT (le_max_right _ _)) hx
  exact max_eq_right (sub_nonpos.mpr (h.trans hg))

/-- A live detector registers the first candidate, so a completely quiet
pair is equivalent to no candidates in either gate. -/
theorem counts_empty_iff (τ : ℝ) {xs ys : List ℝ}
    (hx : ∀ t ∈ xs, 0 ≤ t) (hy : ∀ t ∈ ys, 0 ≤ t) :
    counts τ xs ys = (0, 0) ↔ (xs.length, ys.length) = (0, 0) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [counts, scan]
    | cons y ys => simp [counts, scan, hy y (by simp)]
  | cons x xs => simp [counts, scan, hx x (by simp)]

private theorem scan_full (τ r : ℝ) (ts : List ℝ) :
    (scan τ r ts).1 = ts.length ↔
      (∀ t ∈ ts, r ≤ t) ∧ ts.Pairwise (fun t u => t + max τ 0 ≤ u) := by
  induction ts generalizing r with
  | nil => simp [scan]
  | cons t ts ih =>
    rw [scan, List.length_cons, List.pairwise_cons]
    by_cases h : r ≤ t
    · simp only [ite_eq_left h, Nat.add_right_cancel_iff, ih]
      constructor
      · rintro ⟨hf, hs⟩
        refine ⟨?_, hf, hs⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h
        · exact h.trans ((le_add_of_nonneg_right (le_max_right τ 0)).trans (hf u hu))
      · exact fun h' => h'.2
    · rw [ite_eq_right h]
      refine iff_of_false ?_ (fun e => h (e.1 t (by simp)))
      exact (Nat.lt_succ_of_le (scan_le τ r ts)).ne

/-- A loss occurs precisely when two candidates are closer together than
the dead time. The test includes pairs straddling the two gates. -/
theorem counts_eq_iff (τ : ℝ) {xs ys : List ℝ}
    (h : ∀ t ∈ xs ++ ys, 0 ≤ t) :
    counts τ xs ys = (xs.length, ys.length) ↔
      (xs ++ ys).Pairwise (fun t u => t + max τ 0 ≤ u) := by
  have e := scan_full τ 0 (xs ++ ys)
  rw [scan_append, List.length_append, and_iff_right h] at e
  rw [← e]
  have hx := scan_le τ 0 xs
  have hy := scan_le τ (scan τ 0 xs).2 ys
  simp only [counts, Prod.mk.injEq]
  omega

/-- At zero dead time every candidate in the two chronological lists
is recorded, including ties. -/
theorem counts_zero {xs ys : List ℝ} (h : ∀ t ∈ xs ++ ys, 0 ≤ t)
    (ho : (xs ++ ys).Pairwise (· ≤ ·)) :
    counts 0 xs ys = (xs.length, ys.length) := by
  apply (counts_eq_iff _ h).mpr
  simpa using ho

private theorem scan_empty (τ : ℝ) {xs : List ℝ} (hx : ∀ t ∈ xs, 0 ≤ t) :
    (scan τ 0 xs).1 = 0 ↔ xs.length = 0 := by
  cases xs with
  | nil => simp [scan]
  | cons x xs => simp [scan, hx x (by simp)]

/-- Keep each gate's occupancy while discarding the precise multiplicity. -/
def occupancy (p : ℕ × ℕ) : Bool × Bool := (p.1 != 0, p.2 != 0)

/-- If the gap covers the dead time then the entire two-bit occupancy
pattern survives. Within each gate as many as all but one click can be lost. -/
theorem occupancy_counts {τ T s : ℝ} {xs ys : List ℝ}
    (hT : 0 ≤ T) (hg : T + max τ 0 ≤ s) (hx : ∀ t ∈ xs, 0 ≤ t)
    (he : ∀ t ∈ xs, t ≤ T) (hl : ∀ t ∈ ys, s ≤ t) :
    occupancy (counts τ xs ys) = occupancy (xs.length, ys.length) := by
  have hy : ∀ t ∈ ys.map (fun t => t - s), 0 ≤ t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact sub_nonneg.mpr (hl u hu)
  have h1 : (counts τ xs ys).1 = 0 ↔ xs.length = 0 := scan_empty τ hx
  have h2 : (counts τ xs ys).2 = 0 ↔ ys.length = 0 := by
    rw [residual_counts _ s _ _ hl, recovered hT he hg, scan_empty τ hy, List.length_map]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [occupancy, bne_iff_ne, ne_eq, h1]
  · apply Bool.eq_iff_iff.mpr
    simp only [occupancy, bne_iff_ne, ne_eq, h2]

/-- A timed refinement of a candidate count table P. A sample may contain
continuous arrival times and hidden source information. Require measurable
count events for the counter at each dead time. -/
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

attribute [instance] Refinement.mSpace Refinement.unitMass

namespace Refinement

variable {P : ℕ → ℕ → ℝ} (D : Refinement P)

/-- The actual joint count law, retaining the dependence induced by recovery. -/
def law (τ : ℝ) (n m : ℕ) : ℝ :=
  D.μ.real {a | counts τ (D.early a) (D.late a) = (n, m)}

/-- The output point probabilities are nonnegative. -/
theorem nonneg (τ : ℝ) (n m : ℕ) : 0 ≤ D.law τ n m :=
  measureReal_nonneg

/-- No truncation or factorisation of the input law is needed to normalise
the output distribution. -/
theorem total (τ : ℝ) : HasSum (fun p : ℕ × ℕ => D.law τ p.1 p.2) 1 := by
  let event := fun p => {a | counts τ (D.early a) (D.late a) = p}
  have hd : Pairwise (Function.onFun Disjoint event) := by
    intro p q hpq
    exact Set.disjoint_left.mpr fun _ hp hq => hpq (Eq.trans (Eq.symm hp) hq)
  have hu : ⋃ p, event p = Set.univ := Set.iUnion_eq_univ_iff.mpr fun _ => ⟨_, rfl⟩
  have hs : ∑' p, D.μ (event p) = 1 := by
    rw [← measure_iUnion hd (D.observable τ), hu, measure_univ]
  have ht := ENNReal.hasSum_toReal (f := fun p => D.μ (event p)) (by rw [hs]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun p => measure_ne_top D.μ (event p)), hs,
    ENNReal.toReal_one] at ht
  exact ht

/-- Removing dead time recovers the entire input table, without changing
the gap dynamics of the source. -/
theorem zero : D.law 0 = P := by
  funext n m
  unfold law
  simp_rw [fun a => counts_zero (D.start a) (D.ordered a)]
  exact D.candidate n m

/-- Both gates are empty exactly as often as before the dead time was
introduced. The detector must start each pair live and see no gap triggers. -/
theorem empty (τ : ℝ) : D.law τ 0 0 = P 0 0 := by
  unfold law
  rw [← D.candidate 0 0]
  congr 1
  ext a
  exact counts_empty_iff τ (fun t ht => D.start a t (List.mem_append_left _ ht))
    (fun t ht => D.start a t (List.mem_append_right _ ht))

/-- Probability of at least one pair of candidates closer than the
dead time. By `counts_eq_iff` this is the probability of losing any count. -/
def crowding (τ : ℝ) : ℝ :=
  D.μ.real {a | ¬ (D.early a ++ D.late a).Pairwise (fun t u => t + max τ 0 ≤ u)}

/-- The probability of the decision region S is the sum over exactly those
entries of the full table. -/
theorem region (τ : ℝ) (S : Set (ℕ × ℕ)) :
    ∑' p : S, D.law τ p.val.1 p.val.2 =
      D.μ.real {a | counts τ (D.early a) (D.late a) ∈ S} := by
  let event := fun p : S => {a | counts τ (D.early a) (D.late a) = p.val}
  have hd : Pairwise (Function.onFun Disjoint event) := by
    intro p q hpq
    exact Set.disjoint_left.mpr fun _ hp hq =>
      hpq (Subtype.ext (Eq.trans (Eq.symm hp) hq))
  have hu : ⋃ p : S, event p = {a | counts τ (D.early a) (D.late a) ∈ S} := by
    ext a
    rw [Set.mem_iUnion]
    refine ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
    rintro ⟨p, hp⟩
    change counts τ (D.early a) (D.late a) ∈ S
    rw [show counts τ (D.early a) (D.late a) = p.val from hp]
    exact p.property
  rw [← hu, Measure.real, measure_iUnion hd (fun p => D.observable τ p.val),
    ENNReal.tsum_toReal_eq (fun p => measure_ne_top D.μ (event p))]
  rfl

/-- The whole four-outcome occupancy law is unchanged if the gate
separation covers the dead time. This includes both empty marginals
and places no restriction on the source's memory. -/
theorem pattern {τ T s : ℝ} (hT : 0 ≤ T) (hg : T + max τ 0 ≤ s)
    (he : ∀ a, ∀ t ∈ D.early a, t ≤ T) (hl : ∀ a, ∀ t ∈ D.late a, s ≤ t)
    (b : Bool × Bool) :
    (∑' p : {p | occupancy p = b}, D.law τ p.val.1 p.val.2) =
      ∑' p : {p | occupancy p = b}, P p.val.1 p.val.2 := by
  have h := D.region 0 {p | occupancy p = b}
  rw [D.zero] at h
  rw [D.region, h]
  congr 1
  ext a
  have hx : ∀ t ∈ D.early a, 0 ≤ t := fun t ht => D.start a t (List.mem_append_left _ ht)
  simp only [Set.mem_ofPred_eq, occupancy_counts hT hg hx (he a) (hl a),
    counts_zero (D.start a) (D.ordered a)]

/-- The event used in `crowding` is measurable: its complement says the
counter with dead time and the one without it have identical counts. -/
theorem measurable_crowding (τ : ℝ) :
    MeasurableSet {a | ¬ (D.early a ++ D.late a).Pairwise
      (fun t u => t + max τ 0 ≤ u)} := by
  let event := fun t p => {a | counts t (D.early a) (D.late a) = p}
  have h : {a | ¬ (D.early a ++ D.late a).Pairwise (fun t u => t + max τ 0 ≤ u)} =
      (⋃ p, event τ p ∩ event 0 p)ᶜ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff,
      event, counts_zero (D.start a) (D.ordered a)]
    simp
    rw [eq_comm, counts_eq_iff τ (D.start a)]
  rw [h]
  exact (MeasurableSet.iUnion fun p => (D.observable τ p).inter (D.observable 0 p)).compl

/-- Uniform bound on the change in probability of any count-pair decision
region. The two laws use the same timed input. A numerical application
requires a bound on close pairs from that timing model. -/
theorem risk_bound (τ : ℝ) (S : Set (ℕ × ℕ)) :
    |(∑' p : S, D.law τ p.val.1 p.val.2) - ∑' p : S, P p.val.1 p.val.2| ≤
      D.crowding τ := by
  have h := D.region 0 S
  rw [D.zero] at h
  rw [D.region, h]
  let A := {a | counts τ (D.early a) (D.late a) ∈ S}
  let B := {a | counts 0 (D.early a) (D.late a) ∈ S}
  let C := {a | ¬ (D.early a ++ D.late a).Pairwise (fun t u => t + max τ 0 ≤ u)}
  have same : ∀ a, a ∉ C → (a ∈ A ↔ a ∈ B) := by
    intro a ha
    have eq := (counts_eq_iff τ (D.start a)).mpr (not_not.mp ha)
    simp only [A, B, Set.mem_ofPred_eq, eq, counts_zero (D.start a) (D.ordered a)]
  have upper : A ⊆ B ∪ C := fun a ha => or_iff_not_imp_right.mpr fun hn => (same a hn).mp ha
  have lower : B ⊆ A ∪ C := fun a hb => or_iff_not_imp_right.mpr fun hn => (same a hn).mpr hb
  change |D.μ.real A - D.μ.real B| ≤ D.μ.real C
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add'.mpr ((measureReal_mono upper).trans (measureReal_union_le B C))
  · exact sub_le_iff_le_add'.mpr ((measureReal_mono lower).trans (measureReal_union_le A C))

/-- A witness for every normalised count table. Put all first-gate
candidates at time one and all second-gate candidates at time two.
This is an example of a timing law, without any assumption of Poisson
arrival times or of continuous emission by an atom. -/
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

end Refinement

/-- The two calibrated fluorescence sources keep the same separation
in silence probability under arbitrary dead times. The original means
of 27/10 are recovered at zero dead time only in this statement. -/
theorem matched_silence {Ω : ℝ} (hΩ : Ω^2 = 25/12)
    (A : Refinement (ordinary (-1/2))) (B : Refinement (shelved Ω)) (τ : ℝ) :
    PairMeans (A.law 0) (27/10) (27/10) ∧
    PairMeans (B.law 0) (27/10) (27/10) ∧
    A.law τ 0 0 < 13/1000 ∧ 513/5000 < B.law τ 0 0 := by
  rw [A.zero, B.zero, A.empty, B.empty]
  exact matched_records hΩ

/-- One possible click in each gate, at times 1 and 2. The two clicks
reach the electronics independently with probabilities p and q.
Weight the accepted counts by z and w to form the bivariate generating
polynomial. -/
def twoPulses (τ p q z w : ℝ) : ℝ :=
  let term := fun xs ys => z ^ (counts τ xs ys).1 * w ^ (counts τ xs ys).2
  (1 - p) * (1 - q) * term [] [] + p * (1 - q) * term [1] [] +
    (1 - p) * q * term [] [2] + p * q * term [1] [2]

/-- Waiting the full dead time restores the product of the two Bernoulli
generating functions for these independent pulses. Equality of the pulse
spacing and the dead time suffices. -/
theorem separate_pulses {τ : ℝ} (hτ : τ ≤ 1) (p q z w : ℝ) :
    twoPulses τ p q z w = (1 - p + p * z) * (1 - q + q * w) := by
  have h : 1 + max τ 0 ≤ 2 := by
    linarith [max_le hτ (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [twoPulses, counts, scan, h]
  ring

/-- With recovery longer than the spacing, a first detection blocks
the second. The second count has mean (1−p)q. -/
theorem blocked_pulses {τ : ℝ} (hτ : 1 < τ) (p q z w : ℝ) :
    twoPulses τ p q z w = (1 - p) * (1 - q + q * w) + p * z := by
  have h : ¬ 1 + max τ 0 ≤ 2 := by linarith [le_max_left τ 0]
  norm_num [twoPulses, counts, scan, h]
  ring

/-- Two independent inputs with nontrivial first probability and positive
second probability yield strictly fewer empty pairs than the product of
the measured empty marginals. Independent thinning of these inputs, even
with separate fixed efficiencies for each gate, would preserve independence. -/
theorem induced_dependence {τ p q : ℝ} (hτ : 1 < τ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    twoPulses τ p q 0 1 * twoPulses τ p q 1 0 - twoPulses τ p q 0 0 =
      p * (1 - p) * q ∧ 0 < p * (1 - p) * q := by
  constructor
  · simp only [blocked_pulses hτ]
    ring
  · exact mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) hq.1

/-- At dead time two the candidate at time two is lost. It cannot
extend the recovery time of three, even when the gate changes. -/
theorem rejected_does_not_extend :
    counts 2 [1, 2] [3] = (1, 1) ∧ counts 2 [1] [2] = (1, 0) := by
  norm_num [counts, scan]

end
end PhyslibQuantumOptics.Detector.DeadTime
