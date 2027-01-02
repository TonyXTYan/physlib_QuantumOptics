/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceResource
import PhyslibQuantumOptics.Sources.ReferenceOffset

/-!
# Access criterion with finite bosonic phase references

A fixed local phase adjustment aligns the *mean* relative phasor.
This does not use a phase label from the current trial. If both reference
modes include adjacent occupations, nonzero first circular moment is
necessary and sufficient for some legal CHSH violation in this model.
The forward bound covers all binary POVMs. The constructive reverse
direction needs only a phase adjustment and tilted real-plane tests.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix Real
noncomputable section

variable {ι : Type*} [Fintype ι] (X : Activation.PhaseLaw ι)
variable (N M : ℕ)

theorem resource_table (A : NumberSSR.Test (total N false)) (B : NumberSSR.Test (total M true))
    (x y a b : Bool) :
    NumberSSR.table (resource X N M) A B x y a b =
      ∑ i, X.mass i * NumberSSR.table (shared N M (X.phase i) 0) A B x y a b := by
  simp [resource, NumberSSR.table, Finset.sum_mul, trace_sum,
    trace_smul, Complex.re_sum]

/-- Polar angles are set independently at each station. The offset is
a calibration chosen before the settings, common to both Alice angles. -/
def adjusted (δ : ℝ) (A B : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (resource X N M) (offset N δ (test N false A)) (test M true B)

theorem mean_cos (δ : ℝ) :
    ∑ i, X.mass i * cos (X.phase i + δ) = ‖X.mean‖ * cos (X.mean.arg + δ) := by
  have h : (∑ i, (X.mass i : ℂ) * ph (X.phase i + δ)) =
      (‖X.mean‖ : ℂ) * ph (X.mean.arg + δ) := by
    have he : (‖X.mean‖ : ℂ) * ph X.mean.arg = X.mean := Complex.norm_mul_exp_arg_mul_I _
    rw [ph_add, ← mul_assoc, he]
    simp only [Activation.PhaseLaw.mean, Finset.sum_mul, ph_add, mul_assoc]
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, ph_re] using congrArg Complex.re h

/-- Attenuation from finite occupation support and residual uncertainty. -/
def strength := visibility N * visibility M * ‖X.mean‖

theorem strength_bounds : strength X N M ∈ Set.Ico (0:ℝ) 1 := by
  have h := visibility_range N
  have g := visibility_range M
  have he := mul_nonneg h.1 g.1
  exact ⟨mul_nonneg he (norm_nonneg _), (mul_le_of_le_one_right he X.bound).trans_lt
    ((mul_le_of_le_one_right h.1 g.2.le).trans_lt h.2)⟩

theorem adjusted_table (δ : ℝ) (A B : Bool → ℝ) :
    adjusted X N M δ A B =
      Activation.table 1 (strength X N M * cos (X.mean.arg + δ)) A 0 B 0 := by
  funext x y a b
  simp only [adjusted, resource_table, offset_table, probability, contrast, sub_zero]
  simp only [Activation.table, Activation.middle, Activation.fringe, Pi.zero_apply,
    add_zero, cos_zero, strength]
  let u := (1 + Circuit.sign a * Circuit.sign b * cos (A x) * cos (B y)) / 4
  let v := Circuit.sign a * Circuit.sign b * visibility N * visibility M *
    sin (A x) * sin (B y) / 4
  trans ∑ i, (X.mass i * u + X.mass i * cos (X.phase i + δ) * v)
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold u v
    ring
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, X.total, mean_cos X]
  unfold u v
  ring

/-- Optimal score within the phase-adjusted analyser family. -/
theorem adjusted_maximum :
    IsGreatest {r | ∃ δ A B, |Fine.score (adjusted X N M δ A B) false false| = r}
      (2 * √(1 + strength X N M ^ 2)) := by
  constructor
  · refine ⟨-X.mean.arg, Circuit.alice, Activation.tilt (strength X N M), ?_⟩
    rw [adjusted_table, add_neg_cancel, cos_zero, mul_one, Activation.tuned_score]
    simp [abs_of_nonneg (show 0 ≤ 2 * √(1 + strength X N M ^ 2) by positivity)]
  · rintro r ⟨δ,A,B,rfl⟩
    rw [adjusted_table]
    have h := strength_bounds X N M
    have hu : |strength X N M * cos (X.mean.arg + δ)| ≤ strength X N M := by
      rw [abs_mul, abs_of_nonneg h.1]
      exact mul_le_of_le_one_right h.1 (abs_cos_le_one _)
    apply (Activation.score_le (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)
      (hu.trans h.2.le) ..).trans
    simp only [sub_self, mul_zero, zero_add, mul_one]
    gcongr 2 * √(1 + ?_)
    exact sq_le_sq.mpr (hu.trans (le_abs_self _))

/-- This equivalence quantifies over every local number-preserving
binary POVM. It concerns the specified finite reference states. -/
theorem resource_iff :
    (∃ (A : NumberSSR.Test (total N false)) (B : NumberSSR.Test (total M true)),
      2 < Fine.score (NumberSSR.table (resource X N M) A B) false false) ↔
      N ≠ 0 ∧ M ≠ 0 ∧ X.mean ≠ 0 := by
  constructor
  · rintro ⟨A,B,hs⟩
    by_contra! hz
    have he : N = 0 ∨ M = 0 ∨ X.mean = 0 := by tauto
    have hu := (Fine.local_constraints (resource_local X he A B)).2.2 false false
    exact hs.not_ge ((le_abs_self _).trans hu)
  · rintro ⟨hn,hm,hx⟩
    refine ⟨offset N (-X.mean.arg) (test N false Circuit.alice),
      test M true (Activation.tilt (strength X N M)), ?_⟩
    change 2 < Fine.score (adjusted X N M _ _ _) false false
    rw [adjusted_table, add_neg_cancel, cos_zero, mul_one,
      Activation.tuned_violation_iff (by norm_num), one_mul]
    simp [strength, visibility, hn, hm, hx, show (N:ℝ) + 1 ≠ 0 by positivity,
      show (M:ℝ) + 1 ≠ 0 by positivity]

/-- At quadrature the original plane misses the coherence. A fixed
quarter-turn restores every aligned cell, including at cut-offs of nine. -/
theorem quarter_turn (A B : Bool → ℝ) :
    table N M (π/2) 0 A B ∈ Fine.localPolytope ∧
    NumberSSR.table (shared N M (π/2) 0)
      (offset N (-(π/2)) (test N false A)) (test M true B) = table N M 0 0 A B := by
  constructor
  · exact (all_local_iff ..).mpr (by simp) A B
  rw [offset_table, add_neg_cancel]

/-- No adjustment can recover the coherence lost to an unobserved fair
sign. This covers arbitrary number-conserving POVMs, including those
that use different axes at different occupations. -/
theorem fair_local (A : NumberSSR.Test (total N false)) (B : NumberSSR.Test (total M true)) :
    NumberSSR.table (resource Activation.fairFlip N M) A B ∈ Fine.localPolytope :=
  resource_local _ (Or.inr (Or.inr Activation.fairFlip_mean)) A B

end
end PhyslibQuantumOptics.Reference
