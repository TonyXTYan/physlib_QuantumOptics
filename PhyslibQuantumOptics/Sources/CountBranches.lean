/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.Lindblad
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Evolution resolved by the number of registered photons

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
-/

namespace PhyslibQuantumOptics.Counting

open NormedSpace Filter Set intervalIntegral
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

private def flow (D : Op) (t : ℝ) : Op := exp ((t : ℂ) • D)

omit [CompleteSpace E] in
private theorem flow_zero (D : Op) : flow D 0 = 1 := by
  simp [flow]

private theorem flow_add (D : Op) (s t : ℝ) :
    flow D (s + t) = flow D s * flow D t := by
  let +nondep : NormedAlgebra ℚ (Op) := .restrictScalars ℚ ℂ _
  unfold flow
  rw [Complex.ofReal_add, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

private theorem deriv_flow (D : Op) (t : ℝ) :
    HasDerivAt (flow D) (flow D t * D) t :=
  PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) D (t : ℂ))

private theorem deriv_flow' (D : Op) (t : ℝ) :
    HasDerivAt (flow D) (D * flow D t) t :=
  PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) D (t : ℂ))

@[fun_prop] private theorem continuous_flow (D : Op) : Continuous (flow D) :=
  continuous_iff_continuousAt.mpr fun t => (deriv_flow D t).continuousAt

/-- Add a first registered event at u and use the prescribed evolution after u. -/
private def step (D J : Op) (G : ℝ → Op) (t : ℝ) : Op :=
  ∫ u in (0 : ℝ)..t, G (t-u) * (J * flow D u)

private theorem continuous_step (D J : Op) {G : ℝ → Op} (hG : Continuous G) :
    Continuous (step D J G) :=
  continuous_parametric_intervalIntegral_of_continuous
    (f := fun t u => G (t-u) * (J * flow D u))
    (by unfold Function.uncurry; fun_prop) continuous_id'

private def layers (D J Z : Op) : ℕ → ℝ → Op
  | 0 => flow Z
  | n+1 => step D J (layers D J Z n)

@[fun_prop] private theorem continuous_layers (D J Z : Op) (n : ℕ) :
    Continuous (layers D J Z n) := by
  induction n with
  | zero => exact continuous_flow Z
  | succ n h => exact continuous_step _ _ h

/-- Unnormalised evolution with precisely n registered events in time t.
The no-count generator is D and J inserts one registered event. -/
def branch (D J : Op) (n : ℕ) (t : ℝ) : Op := layers D J D n t

omit [CompleteSpace E] in
/-- Without a count only the no-count generator acts. -/
@[simp] theorem branch_zero (D J : Op) (t : ℝ) :
    branch D J 0 t = exp ((t : ℂ) • D) := rfl

omit [CompleteSpace E] in
/-- Integrate over the first count and count again for the remaining time. -/
theorem branch_succ (D J : Op) (n : ℕ) (t : ℝ) :
    branch D J (n+1) t =
      ∫ u in (0 : ℝ)..t, branch D J n (t-u) * (J * exp ((u : ℂ) • D)) := rfl

/-- Each count map is continuous in the window length in operator norm. -/
@[fun_prop] theorem continuous_branch (D J : Op) (n : ℕ) : Continuous (branch D J n) :=
  continuous_layers D J D n

private theorem split_flow (D J : Op) (t : ℝ) :
    flow (D+J) t = flow D t + step D J (flow (D+J)) t := by
  let F (u : ℝ) := flow (D+J) (t-u) * flow D u
  let G (u : ℝ) := flow (D+J) (t-u) * (J * flow D u)
  have hd (u : ℝ) : HasDerivAt F (-G u) u := by
    have h := (deriv_flow (D+J) (t-u)).scomp u ((hasDerivAt_id' u).const_sub t)
    apply (h.mul (deriv_flow' D u)).congr_deriv
    simp only [Function.comp_apply, neg_smul, one_smul, neg_mul, mul_assoc, add_mul,
      mul_add, G]
    abel
  have hc : Continuous G := by unfold G; fun_prop
  have hi := integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.neg.intervalIntegrable 0 t)
  rw [integral_neg, show F t = flow D t by simp [F, flow_zero],
    show F 0 = flow (D+J) t by simp [F, flow_zero]] at hi
  change _ = _ + ∫ u in (0 : ℝ)..t, G u
  rw [← sub_eq_iff_eq_add', ← neg_sub, ← hi, neg_neg]

private theorem step_sub (D J : Op) {F G : ℝ → Op} (hf : Continuous F) (hg : Continuous G)
    (t : ℝ) : step D J (fun u => F u - G u) t = step D J F t - step D J G t := by
  simp only [step, sub_mul]
  exact integral_sub ((by fun_prop : Continuous fun u => F (t-u) * (J * flow D u)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u => G (t-u) * (J * flow D u)).intervalIntegrable _ _)

private theorem remainder (D J : Op) (n : ℕ) (t : ℝ) :
    flow (D+J) t - (∑ i ∈ Finset.range n, branch D J i t) = layers D J (D+J) n t := by
  induction n generalizing t with
  | zero => simp [layers]
  | succ n ih =>
    let H (i : ℕ) (u : ℝ) := branch D J i (t-u) * (J * flow D u)
    have hi (i : ℕ) : Continuous (H i) := by unfold H; fun_prop
    have hs : (∑ i ∈ Finset.range n, branch D J (i+1) t) =
        step D J (fun x => ∑ i ∈ Finset.range n, branch D J i x) t := by
      change (∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..t, H i u) = _
      rw [← integral_finsetSum (fun i _ => (hi i).intervalIntegrable _ _)]
      simp only [H, step, Finset.sum_mul]
    rw [Finset.sum_range_succ', hs, show branch D J 0 t = flow D t from rfl,
      split_flow D J t, layers]
    have he : layers D J (D+J) n = fun x =>
        flow (D+J) x - (∑ i ∈ Finset.range n, branch D J i x) := funext fun x => (ih x).symm
    rw [he, step_sub D J (continuous_flow _) (continuous_finsetSum _ fun i _ =>
      continuous_branch D J i)]
    abel

private theorem layer_bound (D J Z : Op) {C M T : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ‖flow Z t‖ ≤ C) (hM : ∀ t ∈ Icc 0 T, ‖J * flow D t‖ ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖layers D J Z n t‖ ≤ C * ((M * t) ^ n / n.factorial) := by
  induction n generalizing t with
  | zero => simpa [layers] using hC t ht
  | succ n ih =>
    let F (u : ℝ) := layers D J Z n (t-u) * (J * flow D u)
    let K : ℝ := C * M^n * M / n.factorial
    have hf : Continuous F := by unfold F; fun_prop
    have hg : Continuous (fun u => K * (t-u)^n) := by fun_prop
    have hm : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
    rw [layers, step]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      ((integral_mono_on ht.1 (hf.norm.intervalIntegrable _ _) (hg.intervalIntegrable _ _) ?_).trans ?_)
    · intro u hu
      refine (norm_mul_le _ _).trans ?_
      have hn := ih (t := t-u) ⟨sub_nonneg.mpr hu.2, (sub_le_self t hu.1).trans ht.2⟩
      exact (mul_le_mul_of_nonneg_left (hM u ⟨hu.1, hu.2.trans ht.2⟩)
        (norm_nonneg (layers D J Z n (t-u)))).trans
          ((mul_le_mul_of_nonneg_right hn hm).trans (le_of_eq (by unfold K; rw [mul_pow]; ring)))
    · rw [integral_const_mul, integral_comp_sub_left (fun u => u^n), sub_self, sub_zero,
        integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      unfold K
      exact le_of_eq (by rw [← div_div]; ring)

private theorem uniform_layers (D J Z : Op) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C M : ℝ, ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ‖layers D J Z n t‖ ≤ C * (M ^ n / n.factorial) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (continuous_flow Z).norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (show Continuous (fun u => ‖J * flow D u‖) by fun_prop).continuousOn
  have hc (u : ℝ) (hu : u ∈ Icc 0 T) := hC (mem_image_of_mem _ hu)
  have hm (u : ℝ) (hu : u ∈ Icc 0 T) := hM (mem_image_of_mem _ hu)
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hc T ⟨hT, le_rfl⟩)
  have hm0 : 0 ≤ M := (norm_nonneg _).trans (hm T ⟨hT, le_rfl⟩)
  refine ⟨C, M*T, fun n t ht => (layer_bound D J Z hc hm n ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hm0 ht.1) (mul_le_mul_of_nonneg_left ht.2 hm0) n)
      (Nat.cast_nonneg _)) hc0

private theorem summable_layers (D J Z : Op) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => layers D J Z n t) := by
  obtain ⟨C, M, h⟩ := uniform_layers D J Z ht
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial M).mul_left C)
    fun n => h n t ⟨ht, le_rfl⟩

/-- Summing over all counts gives the evolution with the full generator.
This is convergence of the maps themselves in operator norm. -/
theorem hasSum_branch (D J : Op) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => branch D J n t) (exp ((t : ℂ) • (D + J))) := by
  have hs : Summable (fun n => branch D J n t) := summable_layers D J D ht
  have hr := (summable_layers D J (D+J) ht).tendsto_atTop_zero
  have h := (tendsto_const_nhds (x := flow (D+J) t)).sub hs.hasSum.tendsto_sum_nat
  simp only [remainder D J] at h
  have he := sub_eq_zero.mp (tendsto_nhds_unique h hr)
  change HasSum _ (flow (D+J) t)
  rw [he]
  exact hs.hasSum

private theorem weighted_layers (D J Z : Op) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ => n • layers D J Z n t) := by
  obtain ⟨C, M, h⟩ := uniform_layers D J Z ht
  have hs : Summable (fun n : ℕ => (n : ℝ) * (C * (M ^ n / n.factorial))) := by
    rw [← summable_nat_add_iff 1]
    apply ((Real.summable_pow_div_factorial M).mul_left (C*M)).congr
    intro n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  exact Summable.of_norm_bounded hs fun n => norm_nsmul_le.trans
    (mul_le_mul_of_nonneg_left (h n t ⟨ht, le_rfl⟩) (Nat.cast_nonneg _))

/-- A bound summable over all counts, uniform on any finite time interval. -/
theorem branch_majorant (D J : Op) {T : ℝ} (hT : 0 ≤ T) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖branch D J n t‖ ≤ b n := by
  obtain ⟨C, M, h⟩ := uniform_layers D J D hT
  exact ⟨_, (Real.summable_pow_div_factorial M).mul_left C, h⟩

/-- Both the individual branches and the unobserved tail remain summable
in operator norm after multiplication by the count at the cutoff. -/
theorem weighted_summable (D J : Op) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ => n • branch D J n t) ∧
    Summable (fun n : ℕ => n • (exp ((t:ℂ) • (D+J)) -
      ∑ k ∈ Finset.range n, branch D J k t)) := by
  refine ⟨weighted_layers D J D ht, ?_⟩
  apply (weighted_layers D J (D+J) ht).congr
  intro n
  change _ = n • (flow (D+J) t - ∑ k ∈ Finset.range n, branch D J k t)
  rw [remainder]

/-- A fixed total n is partitioned over the earlier interval s and later
interval t. Keep the conditional state at the boundary when multiplying
the maps, even when the input is stationary. -/
theorem branch_add (D J : Op) (n : ℕ) (s t : ℝ) :
    branch D J n (s+t) = ∑ k ∈ Finset.range (n+1),
      branch D J (n-k) t * branch D J k s := by
  induction n generalizing s t with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero]
    rw [add_comm]
    exact flow_add D _ _
  | succ n ih =>
    let F (u : ℝ) := branch D J n (s+t-u) * (J * flow D u)
    have hf : Continuous F := by unfold F; fun_prop
    have left : (∫ u in (0 : ℝ)..s, F u) =
        ∑ k ∈ Finset.range (n+1), branch D J (n-k) t * branch D J (k+1) s := by
      let H (k : ℕ) (u : ℝ) := branch D J k (s-u) * (J * flow D u)
      have hc (k : ℕ) : Continuous (H k) := by unfold H; fun_prop
      have he (k : ℕ) : branch D J (n-k) t * branch D J (k+1) s =
          ∫ u in (0 : ℝ)..s, branch D J (n-k) t * H k u :=
        ((ContinuousLinearMap.mul ℂ (Op) (branch D J (n-k) t)).intervalIntegral_comp_comm
          ((hc k).intervalIntegrable 0 s)).symm
      simp_rw [he]
      rw [← integral_finsetSum (f := fun k u => branch D J (n-k) t * H k u) (fun k _ =>
        (continuous_const.mul (hc k)).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold F H
      rw [show s+t-u = s-u+t by ring, ih, Finset.sum_mul]
      simp only [mul_assoc]
    have right : (∫ u in s..s+t, F u) = branch D J (n+1) t * branch D J 0 s := by
      let G (u : ℝ) := branch D J n (t-u) * (J * flow D u)
      have hc : Continuous G := by unfold G; fun_prop
      have h := ((ContinuousLinearMap.mul ℂ (Op)).flip (flow D s)).intervalIntegral_comp_comm
        (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      change (∫ u in (0 : ℝ)..t, G u * flow D s) =
        branch D J (n+1) t * branch D J 0 s at h
      have he := integral_comp_add_left (a := 0) (b := t) F s
      rw [add_zero] at he
      rw [← he, ← h]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold F G
      rw [show s+t-(s+u) = t-u by ring, add_comm s u, flow_add]
      simp only [mul_assoc]
    change (∫ u in (0 : ℝ)..s+t, F u) = _
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 s)
        (hf.intervalIntegrable s (s+t)), left, right,
      Finset.sum_range_succ' (fun k => branch D J (n+1-k) t * branch D J k s) (n+1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]

end
end PhyslibQuantumOptics.Counting
