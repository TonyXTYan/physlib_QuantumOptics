/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityBell
import PhyslibQuantumOptics.Sources.CVBound
import PhyslibQuantumOptics.Sources.CVLimit

/-!
# Supremum of the real-displacement parity experiment

Represent the exponent by a squared length in the squeezed position
plane. For distinct settings on both arms the four vectors form a
non-degenerate parallelogram. The triangle inequality for the fourth
length is then strict. Increasing the squeezing while shrinking the
displacements makes the limiting collinear configuration accessible.
The supremum covers all four CHSH sign conventions and their negatives.
-/

namespace PhyslibQuantumOptics.CV.Parity
open PhyslibQuantumMechanics Real Filter
noncomputable section

/-- Squeezed position coordinates represented by a vector in the plane. -/
def leg (r a b : ℝ) : ℂ :=
  ⟨cosh r * a - sinh r * b, cosh r * b - sinh r * a⟩

theorem leg_eq (r a b : ℝ) :
    joint r a b = exp (-‖leg r a b‖^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [leg, joint, quad, A, B, cosh_two_mul, sinh_two_mul]
  ring_nf

private def area (x y : ℂ) := x.re * y.im - x.im * y.re

private theorem flat {x y : ℂ} (h : ‖x+y‖ = ‖x‖ + ‖y‖) : area x y = 0 := by
  have hh := congrArg (· ^ 2) h
  rw [add_sq ‖x‖, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm] at hh
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im] at hh
  have he : x.re * y.re + x.im * y.im = ‖x‖ * ‖y‖ := by linarith
  have hs := congrArg (· ^ 2) he
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hs
  apply sq_eq_zero_iff.mp
  unfold area
  linear_combination -hs

private theorem flat_three {x y z : ℂ} (h : ‖x+y+z‖ = ‖x‖+‖y‖+‖z‖) :
    area (x+y) (x+z) = 0 := by
  have hxy := flat (show ‖x+y‖ = ‖x‖+‖y‖ by
    linarith [norm_add_le (x+y) z, norm_add_le x y])
  have hxz := flat (show ‖x+z‖ = ‖x‖+‖z‖ by
    rw [add_right_comm] at h
    linarith [norm_add_le (x+z) y, norm_add_le x z])
  have hyz := flat (show ‖y+z‖ = ‖y‖+‖z‖ by
    rw [add_assoc, add_comm x] at h
    linarith [norm_add_le (y+z) x, norm_add_le y z])
  simp only [area, Complex.add_re, Complex.add_im] at *
  linear_combination hxz - hxy + hyz

theorem strict_length (r a b c d : ℝ) (ha : a ≠ c) (hb : b ≠ d) :
    ‖leg r c d‖ < ‖leg r a b‖ + ‖leg r a d‖ + ‖leg r c b‖ := by
  let x := -leg r a b
  let y := leg r a d
  let z := leg r c b
  have he : leg r c d = x+y+z := by
    apply Complex.ext <;> simp [x, y, z, leg]
  rw [he, ← norm_neg (leg r a b)]
  refine lt_of_le_of_ne ((norm_add_le (x+y) z).trans
    (add_le_add_left (norm_add_le x y) _)) ?_
  intro h
  have hf := flat_three (x := x) (y := y) (z := z) h
  apply mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  simp only [area, x, y, z, leg, Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im] at hf
  linear_combination -hf - (a-c)*(b-d)*cosh_sq_sub_sinh_sq r

/-- Every finite squeezing and every choice of four real displacements
gives a strict bound, including repeated settings and reversed signs. -/
theorem strict_bound (r : ℝ) (u v : Bool → ℝ) (x y : Bool) :
    |Fine.score (table r u v) x y| < ceiling := by
  rw [score, abs_lt]
  constructor
  · linarith [ceiling_gt, (joint_mem r (u x) (v y)).1, (joint_mem r (u x) (v (!y))).1,
      (joint_mem r (u (!x)) (v y)).1, (joint_mem r (u (!x)) (v (!y))).2]
  by_cases ha : u x = u (!x)
  · rw [ha]
    linarith [ceiling_gt, (joint_mem r (u (!x)) (v y)).2]
  by_cases hb : v y = v (!y)
  · rw [hb]
    linarith [ceiling_gt, (joint_mem r (u x) (v (!y))).2]
  simp only [leg_eq]
  refine lt_of_lt_of_le (sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg ?_)) _)
    (gaussian_bound _ _ _)
  exact pow_lt_pow_left₀ (strict_length r _ _ _ _ ha hb) (norm_nonneg _) (by norm_num)

/-- Absolute scores allowed by arbitrary finite squeezing and real
displacements, taking any corner as the positive reference setting. -/
def scores : Set ℝ :=
  {s | ∃ (r : ℝ) (u v : Bool → ℝ) (x y : Bool), |Fine.score (table r u v) x y| = s}

/-- The sharp least upper bound is (8/3) · 3^(−1/8). -/
theorem supremum : IsLUB scores ceiling := by
  constructor
  · rintro _ ⟨r,u,v,x,y,rfl⟩
    exact (strict_bound r u v x y).le
  intro b hb
  let w := log 3 / 8
  apply le_of_tendsto layout_limit
  filter_upwards with r
  have h := hb (show |Fine.score (table r (alice r w) (bob r w)) false false| ∈ scores
    from ⟨r,_,_,false,false,rfl⟩)
  have := (le_abs_self _).trans h
  rw [score] at this
  exact this

end
end PhyslibQuantumOptics.CV.Parity
