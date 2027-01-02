/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountBranches
import Mathlib.Analysis.Matrix.Order

/-!
# Joint counts with an unobserved gap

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
-/

namespace PhyslibQuantumOptics.Counting

open Matrix NormedSpace MeasureTheory intervalIntegral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ
local notation "Op" => M →L[ℂ] M

/-- The real trace used for the weight of an unnormalised state. -/
def weight (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((traceLinearMap ι ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)

/-- Positivity of every count map follows by integrating the positive
states associated with all possible first count times. -/
theorem branch_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [ClosedIciTopology E] (D J : E →L[ℂ] E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ t : ℝ, 0 ≤ t → ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ exp ((t:ℂ) • D) ρ)
    (hJ : ∀ {ρ : E}, 0 ≤ ρ → 0 ≤ J ρ)
    {ρ : E} (hρ : 0 ≤ ρ) : 0 ≤ branch D J n t ρ := by
  induction n generalizing ρ t with
  | zero => exact hD t ht hρ
  | succ n ih =>
    let F := fun u : ℝ => branch D J n (t-u) * (J * branch D J 0 u)
    have hc : Continuous F := by unfold F; fun_prop
    change 0 ≤ (∫ u in (0 : ℝ)..t, F u) ρ
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 t),
      integral_of_le ht]
    apply MeasureTheory.integral_nonneg_of_ae
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      ih (sub_nonneg.mpr hu.2) (hJ (hD u hu.1.le hρ))

/-- For a finite system every outcome sends a positive semidefinite input
to a positive semidefinite weighted state. -/
theorem branch_pos (D J : Op) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ t : ℝ, 0 ≤ t → ∀ {ρ : M}, ρ.PosSemidef → (exp ((t:ℂ) • D) ρ).PosSemidef)
    (hJ : ∀ {ρ : M}, ρ.PosSemidef → (J ρ).PosSemidef)
    {ρ : M} (hρ : ρ.PosSemidef) : (branch D J n t ρ).PosSemidef := by
  simp only [← Matrix.nonneg_iff_posSemidef] at hD hJ hρ ⊢
  exact branch_nonneg D J n ht hD hJ hρ

/-- A count-indexed family of positive maps. Ignoring the record gives
the trace-preserving map `total`. The sum is in operator norm. -/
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

/-- A count window from bounded generators. The no-count evolution
can include unobserved jumps, such as emissions missed by the detector. -/
def window (D J : Op) {t : ℝ} (ht : 0 ≤ t)
    (hD : ∀ t : ℝ, 0 ≤ t → ∀ {ρ : M}, ρ.PosSemidef → (exp ((t:ℂ) • D) ρ).PosSemidef)
    (hJ : ∀ {ρ : M}, ρ.PosSemidef → (J ρ).PosSemidef)
    (htr : ∀ ρ : M, (exp ((t:ℂ) • (D+J)) ρ).trace = ρ.trace) : Window ι where
  out n := branch D J n t
  total := exp ((t:ℂ) • (D+J))
  positive n := branch_pos D J n ht hD hJ
  sum := hasSum_branch D J ht
  trace := htr

/-- Probability of n counts given a density matrix. -/
def Window.prob (A : Window ι) (ρ : M) (n : ℕ) : ℝ := (A.out n ρ).trace.re

/-- Ignoring the counts means summing the weighted states. -/
theorem Window.hasSum_out (A : Window ι) (ρ : M) :
    HasSum (fun n => A.out n ρ) (A.total ρ) :=
  A.sum.mapL (ContinuousLinearMap.apply ℂ M ρ)

/-- The record probabilities sum to the input weight, including
when the input is itself one outcome of a previous observation. -/
theorem Window.hasSum_prob (A : Window ι) (ρ : M) : HasSum (A.prob ρ) ρ.trace.re := by
  have h : HasSum (A.prob ρ) (A.total ρ).trace.re := (A.hasSum_out ρ).mapL (weight ι)
  rw [A.trace ρ] at h
  exact h

/-- The state after a window, an unobserved gap and a second window
is weighted by the probabilities of both outcomes in temporal order. -/
def joint (A B : Window ι) (gap : Op) (ρ : M) (n m : ℕ) : ℝ :=
  (B.out m (gap (A.out n ρ))).trace.re

/-- Summing over the later observation leaves the earlier probability. -/
theorem joint_first (A B : Window ι) (gap : Op) (ρ : M)
    (htr : ∀ σ : M, (gap σ).trace = σ.trace) (n : ℕ) :
    HasSum (joint A B gap ρ n) (A.prob ρ n) := by
  have h := B.hasSum_prob (gap (A.out n ρ))
  rw [htr] at h
  exact h

/-- Summing over the earlier observation propagates the state through
the full first window and gap before counting in the second. -/
theorem joint_second (A B : Window ι) (gap : Op) (ρ : M) (m : ℕ) :
    HasSum (fun n => joint A B gap ρ n m) (B.prob (gap (A.total ρ)) m) :=
  (((A.hasSum_out ρ).mapL gap).mapL (B.out m)).mapL (weight ι)

/-- If the gap replaces each input with its weight times the same
density matrix σ, the two count probabilities factorise. -/
theorem joint_of_reset (A B : Window ι) (gap : Op) {ρ : M} (hρ : ρ.PosSemidef)
    (σ : M) (hreset : ∀ τ, gap τ = τ.trace • σ) (n m : ℕ) :
    joint A B gap ρ n m = A.prob ρ n * B.prob σ m := by
  have hi := (Complex.nonneg_iff.mp (A.positive n hρ).trace_nonneg).2.symm
  rw [joint, hreset, map_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, hi, zero_mul, sub_zero]
  rfl

/-- Reassemble a nonnegative double sum from its rows. -/
theorem hasSum_rows {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {s : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hrow : ∀ n, HasSum (fun m => f (n, m)) (g n))
    (hg : HasSum g s) : HasSum f s := by
  have he : (fun n => ∑' m, f (n,m)) = g := funext fun n => (hrow n).tsum_eq
  have hs : Summable f := (summable_prod_of_nonneg hf).mpr
    ⟨fun n => (hrow n).summable, he.symm ▸ hg.summable⟩
  rw [← hg.tsum_eq, ← he, ← hs.tsum_prod]
  exact hs.hasSum

/-- Joint probabilities are nonnegative and sum to one over all pairs.
No independence between windows is assumed. -/
theorem joint_law (A B : Window ι) (gap : Op) {ρ : M}
    (hgap : ∀ {σ : M}, σ.PosSemidef → (gap σ).PosSemidef)
    (htr : ∀ σ : M, (gap σ).trace = σ.trace)
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    (∀ n m, 0 ≤ joint A B gap ρ n m) ∧
    HasSum (fun p : ℕ × ℕ => joint A B gap ρ p.1 p.2) 1 := by
  have hp (n m : ℕ) : 0 ≤ joint A B gap ρ n m :=
    (B.positive m (hgap (A.positive n hρ))).trace_nonneg.1
  exact ⟨hp, hasSum_rows (fun p => hp p.1 p.2) (joint_first A B gap ρ htr)
    (by simpa [h1] using A.hasSum_prob ρ)⟩

/-- Normalise the earlier weighted state only for an outcome with positive
probability. The later window uses this state after the gap. -/
theorem joint_conditional (A B : Window ι) (gap : Op) (ρ : M) {n : ℕ}
    (hn : 0 < A.prob ρ n) (m : ℕ) :
    (((A.prob ρ n)⁻¹ • A.out n ρ).trace.re = 1) ∧
      joint A B gap ρ n m / A.prob ρ n =
        B.prob (gap ((A.prob ρ n)⁻¹ • A.out n ρ)) m := by
  constructor
  · rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact inv_mul_cancel₀ hn.ne'
  · unfold Window.prob joint
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv, mul_comm]

/-- Given a possible first observation, the normalised state entering the
gap is a density matrix and the later conditional probabilities sum to one. -/
theorem joint_conditional_law (A B : Window ι) (gap : Op) {ρ : M}
    (hgap : ∀ {σ : M}, σ.PosSemidef → (gap σ).PosSemidef)
    (htr : ∀ σ : M, (gap σ).trace = σ.trace) (hρ : ρ.PosSemidef)
    {n : ℕ} (hn : 0 < A.prob ρ n) :
    let σ := (A.prob ρ n)⁻¹ • A.out n ρ
    σ.PosSemidef ∧ σ.trace = 1 ∧
    (∀ m, 0 ≤ joint A B gap ρ n m / A.prob ρ n) ∧
    HasSum (fun m => joint A B gap ρ n m / A.prob ρ n) 1 := by
  intro σ
  have hσ : σ.PosSemidef := (A.positive n hρ).smul (inv_nonneg.mpr hn.le)
  refine ⟨hσ, ?_, ?_, ?_⟩
  · exact Complex.ext (joint_conditional A B gap ρ hn 0).1
      (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm
  · intro m
    rw [(joint_conditional A B gap ρ hn m).2]
    exact (B.positive m (hgap hσ)).trace_nonneg.1
  · have h := (joint_first A B gap ρ htr n).div_const (A.prob ρ n)
    rw [div_self hn.ne'] at h
    exact h

end
end PhyslibQuantumOptics.Counting
