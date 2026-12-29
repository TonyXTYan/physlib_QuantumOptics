/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVOptimum
import PhyslibQuantumOptics.Sources.PhaseKernel

/-!
# The Gaussian bound for arbitrary phase-space centres

Group the four real coordinates into two lengths, for position and
momentum. In each plane either the fourth length is strictly below the
sum of the others or that plane contributes a product kernel on the
four settings. A strict inequality in either plane suffices. If both
are products the correlation matrix has rank at most one.
-/

namespace PhyslibQuantumOptics.CV.Phase
open Real
noncomputable section

private def radial (r a b : ℝ) := ‖Parity.leg r a b‖

private theorem plane (r a b c d : ℝ) :
    radial r c d ≤ radial r a b + radial r a d + radial r c b ∧
    (radial r c d < radial r a b + radial r a d + radial r c b ∨
     CV.joint r a b * CV.joint r c d = CV.joint r a d * CV.joint r c b) := by
  have nn (x y) : 0 ≤ radial r x y := norm_nonneg _
  by_cases h : a = c
  · subst c
    exact ⟨by linarith [nn a b], Or.inr (mul_comm ..)⟩
  by_cases k : b = d
  · subst d
    exact ⟨by linarith [nn a b], Or.inr rfl⟩
  have hs := Parity.strict_length r a b c d h k
  exact ⟨hs.le, Or.inl hs⟩

/-- Two lengths encode the norm of the four-dimensional Gaussian vector. -/
private def pair (r : ℝ) (a b : ℂ) : ℂ :=
  ⟨radial r a.re b.re, radial r a.im (-b.im)⟩

private theorem kernel (r : ℝ) (a b : ℂ) :
    joint r a b = exp (-‖pair r a b‖^2) := by
  rw [joint, Parity.leg_eq, Parity.leg_eq, ← exp_add, Complex.sq_norm (pair ..),
    Complex.normSq_apply]
  simp only [pair, radial]
  ring_nf

private theorem geometry (r : ℝ) (a b c d : ℂ) :
    ‖pair r c d‖ < ‖pair r a b‖ + ‖pair r a d‖ + ‖pair r c b‖ ∨
    joint r a b * joint r c d = joint r a d * joint r c b := by
  obtain ⟨hp,ep⟩ := plane r a.re b.re c.re d.re
  obtain ⟨hq,eq⟩ := plane r a.im (-b.im) c.im (-d.im)
  by_cases h : CV.joint r a.re b.re * CV.joint r c.re d.re =
      CV.joint r a.re d.re * CV.joint r c.re b.re ∧
      CV.joint r a.im (-b.im) * CV.joint r c.im (-d.im) =
      CV.joint r a.im (-d.im) * CV.joint r c.im (-b.im)
  · right
    unfold joint
    rw [mul_mul_mul_comm, h.1, h.2, mul_mul_mul_comm]
  left
  refine lt_of_lt_of_le (b := ‖pair r a b + pair r a d + pair r c b‖) ?_
    ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _))
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [pair, Complex.add_re, Complex.add_im, ← sq]
  have nr (u v) : 0 ≤ radial r u v := norm_nonneg _
  rcases ep with ep|ep
  · exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ ep (nr ..) (by norm_num))
      (pow_le_pow_left₀ (nr ..) hq _)
  · exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (nr ..) hp _)
      (pow_lt_pow_left₀ (eq.resolve_right (fun hq' => h ⟨ep,hq'⟩)) (nr ..) (by norm_num))

/-- The full phase-space family has the same strict upper bound.
The rank-one case already obeys the classical bound. -/
theorem kernel_bound (r : ℝ) (a b c d : ℂ) :
    joint r a b + joint r a d + joint r c b - joint r c d < ceiling := by
  rcases geometry r a b c d with h|h
  · simp only [kernel]
    refine lt_of_lt_of_le (sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg ?_)) _)
      (gaussian_bound _ _ _)
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
  · have hx := mul_le_of_le_one_left (joint_mem r c d).1.le (joint_mem r a b).2
    rw [h] at hx
    have hm := mul_nonneg (sub_nonneg.mpr (joint_mem r a d).2)
      (sub_nonneg.mpr (joint_mem r c b).2)
    linarith [ceiling_gt, (joint_mem r a b).2]

end
end PhyslibQuantumOptics.CV.Phase
