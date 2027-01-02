/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.JointWindows

/-!
# A marked photon and the mean count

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
-/

namespace PhyslibQuantumOptics.Counting

open NormedSpace Filter Set intervalIntegral
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

private def run (G : Op) (t : ℝ) : Op := exp ((t:ℂ) • G)

omit [CompleteSpace E] in
@[simp] private theorem run_zero (G : Op) : run G 0 = 1 := by simp [run]

private theorem run_add (G : Op) (s t : ℝ) : run G (s+t) = run G s * run G t := by
  have h := branch_add G 0 0 t s
  rw [Finset.sum_range_one, Nat.sub_zero, add_comm t s] at h
  exact h

private theorem deriv_run (G : Op) (t : ℝ) : HasDerivAt (run G) (G * run G t) t :=
  PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) G (t:ℂ))

private theorem deriv_run_right (G : Op) (t : ℝ) : HasDerivAt (run G) (run G t * G) t :=
  PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) G (t:ℂ))

@[fun_prop] private theorem continuous_run (G : Op) : Continuous (run G) :=
  continuous_branch G 0 0

/-- Backward master equation. Extending the start of the record by a
short time either changes the input by D or consumes one of the counts. -/
theorem hasDerivAt_branch_succ (D J : Op) (n : ℕ) (t : ℝ) :
    HasDerivAt (branch D J (n+1)) (branch D J n t * J + branch D J (n+1) t * D) t := by
  let F (u : ℝ) := branch D J n u * J * run D (-u)
  have hc : Continuous F := by unfold F; fun_prop
  have he (s : ℝ) : branch D J (n+1) s = (∫ u in (0 : ℝ)..s, F u) * run D s := by
    let H (u : ℝ) := branch D J n (s-u) * (J * run D u)
    have hh := integral_comp_sub_left (a := 0) (b := s) H s
    rw [sub_self, sub_zero] at hh
    have hi := ((ContinuousLinearMap.mul ℂ (Op)).flip (run D s)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    change (∫ u in (0 : ℝ)..s, F u * run D s) = (∫ u in (0 : ℝ)..s, F u) * run D s at hi
    change (∫ u in (0 : ℝ)..s, H u) = _
    rw [← hh, ← hi]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold F H
    rw [sub_sub_cancel, show s-u = -u+s by ring, run_add, mul_assoc,
      mul_assoc]
  have hd := integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [show branch D J (n+1) = _ from funext he]
  apply (hd.mul (deriv_run_right D t)).congr_deriv
  unfold F
  rw [mul_assoc _ (run D (-t)), ← run_add, neg_add_cancel, run_zero, mul_one, mul_assoc]

private def tail (D J : Op) (n : ℕ) (t : ℝ) : Op :=
  run (D+J) t - ∑ k ∈ Finset.range n, branch D J k t

omit [CompleteSpace E] in
private theorem tail_succ (D J : Op) (n : ℕ) (t : ℝ) :
    tail D J (n+1) t = tail D J n t - branch D J n t := by
  simp only [tail, Finset.sum_range_succ, sub_add_eq_sub_sub]

omit [CompleteSpace E] in
private theorem tail_zero (D J : Op) (n : ℕ) : tail D J (n+1) 0 = 0 := by
  induction n with
  | zero => simp [tail, run]
  | succ n ih => rw [tail_succ, ih, branch_succ]; simp

private theorem deriv_tail (D J : Op) (n : ℕ) (t : ℝ) :
    HasDerivAt (tail D J (n+1))
      (tail D J (n+1) t * (D+J) + branch D J n t * J) t := by
  have he (k : ℕ) : tail D J (k+1) = fun x => tail D J k x - branch D J k x :=
    funext (tail_succ D J k)
  induction n with
  | zero =>
    rw [he, show tail D J 0 = run (D+J) from by ext; simp [tail],
      show branch D J 0 = run D from rfl]
    apply ((deriv_run_right (D+J) t).sub (deriv_run_right D t)).congr_deriv
    simp only [sub_mul, mul_add]
    abel
  | succ n ih =>
    rw [he]
    apply (ih.sub (hasDerivAt_branch_succ D J n t)).congr_deriv
    simp only [sub_mul, mul_add]
    abel

private theorem tail_integral (D J : Op) (n : ℕ) (t : ℝ) :
    tail D J (n+1) t = ∫ u in (0 : ℝ)..t, branch D J n u * J * run (D+J) (t-u) := by
  let F (u : ℝ) := tail D J (n+1) u * run (D+J) (t-u)
  let G (u : ℝ) := branch D J n u * J * run (D+J) (t-u)
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have h := (deriv_run (D+J) (t-u)).scomp u ((hasDerivAt_id' u).const_sub t)
    apply ((deriv_tail D J n u).mul h).congr_deriv
    simp only [Function.comp_apply, neg_smul, one_smul, mul_neg, mul_assoc, add_mul, G]
    abel
  have hc : Continuous G := by unfold G; fun_prop
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable 0 t)
  rw [show F t = tail D J (n+1) t by simp [F], show F 0 = 0 by simp [F, tail_zero],
    sub_zero] at h
  exact h.symm

/-- Unnormalised output with one count marked in all possible ways.
The time variable u is measured backwards from the end of the record. -/
def marked (D J : Op) (t : ℝ) : Op :=
  ∫ u in (0 : ℝ)..t, exp ((u:ℂ) • (D+J)) * J * exp (((t-u:ℝ):ℂ) • (D+J))

/-- Split a record of duration t + s at time t. One mark belongs
to the earlier window or to the later one. -/
theorem marked_add (D J : Op) (t s : ℝ) :
    marked D J (t+s) = exp ((s:ℂ) • (D+J)) * marked D J t +
      marked D J s * exp ((t:ℂ) • (D+J)) := by
  let R := run (D+J)
  let F (r u : ℝ) := R u * J * R (r-u)
  have hc (r : ℝ) : Continuous (F r) := by unfold F R; fun_prop
  have left : (∫ u in (0 : ℝ)..s, F (t+s) u) = marked D J s * R t := by
    have h := ((ContinuousLinearMap.mul ℂ (Op)).flip (R t)).intervalIntegral_comp_comm
      ((hc s).intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    change (∫ u in (0 : ℝ)..s, F s u * R t) = marked D J s * R t at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold F R
    rw [show t+s-u = (s-u)+t by ring, run_add, mul_assoc _ _ (run _ t)]
  have right : (∫ u in s..t+s, F (t+s) u) = R s * marked D J t := by
    have h := (ContinuousLinearMap.mul ℂ (Op) (R s)).intervalIntegral_comp_comm
      ((hc t).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    change (∫ u in (0 : ℝ)..t, R s * F t u) = R s * marked D J t at h
    have he := integral_comp_add_left (a := 0) (b := t) (F (t+s)) s
    rw [add_zero, add_comm s t] at he
    rw [← he, ← h]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold F R
    rw [show t+s-(s+u) = t-u by ring, run_add]
    simp only [mul_assoc]
  change (∫ u in (0 : ℝ)..t+s, F (t+s) u) = _
  rw [← integral_add_adjacent_intervals ((hc _).intervalIntegrable 0 s)
    ((hc _).intervalIntegrable s (t+s)), left, right, add_comm]
  rfl

private theorem hasSum_tail (D J : Op) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => tail D J (n+1) t) (marked D J t) := by
  obtain ⟨b, hb, hbound⟩ := branch_majorant D J ht
  let G (u : ℝ) := J * run (D+J) (t-u)
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := t)).bddAbove_image hc.norm.continuousOn
  have hK' (u : ℝ) (hu : u ∈ Icc 0 t) : ‖G u‖ ≤ K := hK (mem_image_of_mem _ hu)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' t ⟨ht, le_rfl⟩)
  let F (n : ℕ) (u : ℝ) := branch D J n u * G u
  have hF (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have he : HasSum (fun n => ∫ u in (0 : ℝ)..t, F n u)
      (∫ u in (0 : ℝ)..t, run (D+J) u * G u) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n * K)
    · exact fun n => (hF n).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le ht] at hu
      have hi := Ioc_subset_Icc_self hu
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hK' u hi)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hbound n _ hi) hK0))
    · exact Eventually.of_forall fun _ _ => hb.mul_right K
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun u hu => ?_
      rw [uIoc_of_le ht] at hu
      exact (hasSum_branch D J hu.1.le).mul_right (G u)
  simp only [tail_integral, marked, run, F, G, mul_assoc] at he ⊢
  exact he

omit [CompleteSpace E] in
private theorem weighted_partial (D J : Op) (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, k • branch D J k t =
      (∑ k ∈ Finset.range n, tail D J (k+1) t) - n • tail D J n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      succ_nsmul, tail_succ D J n t, nsmul_sub]
    abel

/-- The mean output weighted by the count equals the integral with one
marked jump. The proof uses the uniform bound and a vanishing weighted
tail, without assuming the existence of a first moment. -/
theorem hasSum_marked (D J : Op) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => n • branch D J n t) (marked D J t) := by
  obtain ⟨hw, hr⟩ := weighted_summable D J ht
  have he := hw.hasSum.tendsto_sum_nat
  simp only [weighted_partial, tail, run] at he
  have hl := (hasSum_tail D J ht).tendsto_sum_nat.sub hr.tendsto_atTop_zero
  rw [sub_zero] at hl
  rw [← tendsto_nhds_unique he hl]
  exact hw.hasSum

end Maps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "Op" => M →L[ℂ] M

/-- Mean count for an arbitrary initial state, retaining the dependence
of the bright rate on the dynamics during the window. -/
theorem mean_count (D J : Op) {t : ℝ} (ht : 0 ≤ t)
    (htr : ∀ u : ℝ, 0 ≤ u → ∀ σ : M, (exp ((u:ℂ) • (D+J)) σ).trace = σ.trace)
    (ρ : M) :
    HasSum (fun n : ℕ => (branch D J n t ρ).trace.re * n)
      (∫ u in (0 : ℝ)..t, (J (exp ((u:ℂ) • (D+J)) ρ)).trace.re) := by
  let F (u : ℝ) := run (D+J) u * J * run (D+J) (t-u)
  have hc : Continuous F := by unfold F; fun_prop
  have hp : Continuous fun u => F u ρ := by fun_prop
  have he : weight ι (marked D J t ρ) =
      ∫ u in (0 : ℝ)..t, (J (exp ((u:ℂ) • (D+J)) ρ)).trace.re := by
    change weight ι ((∫ u in (0 : ℝ)..t, F u) ρ) = _
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 t),
      ← (weight ι).intervalIntegral_comp_comm (hp.intervalIntegrable _ _)]
    have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun u : ℝ => (J (exp ((u:ℂ) • (D+J)) ρ)).trace.re) t
    rw [sub_self, sub_zero] at hr
    rw [← hr]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    exact congrArg Complex.re (htr u hu.1 (J (run (D+J) (t-u) ρ)))
  rw [← he]
  apply (((hasSum_marked D J ht).mapL (ContinuousLinearMap.apply ℂ M ρ)).mapL
    (weight ι)).congr_fun
  intro n
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm]
  rfl

/-- Under stationary input the expected registered count is the
initial registration rate times the duration. -/
theorem stationary_mean (D J : Op) {t : ℝ} (ht : 0 ≤ t)
    (htr : ∀ u : ℝ, 0 ≤ u → ∀ σ : M, (exp ((u:ℂ) • (D+J)) σ).trace = σ.trace)
    {ρ : M} (hfix : ∀ u : ℝ, 0 ≤ u → exp ((u:ℂ) • (D+J)) ρ = ρ) :
    HasSum (fun n : ℕ => (branch D J n t ρ).trace.re * n) ((J ρ).trace.re * t) := by
  have hm := mean_count D J ht htr ρ
  have he : (∫ u in (0 : ℝ)..t, (J (exp ((u:ℂ) • (D+J)) ρ)).trace.re) =
      ∫ _ in (0 : ℝ)..t, (J ρ).trace.re := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    rw [hfix u hu.1]
  rw [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hm
  exact hm

end
end PhyslibQuantumOptics.Counting
