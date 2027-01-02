/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian overlaps of a two-mode squeezed vacuum

The hyperbolic transformation of the two position coordinates pulls
the vacuum back to the real squeezed amplitude. Reflection about a
displaced centre implements displaced number parity. Completing the
square gives the overlaps for reflection on either arm or on both
arms, including the normalisation and integrability of the position
density. The displacement parameters are real and in oscillator units.
-/

namespace PhyslibQuantumOptics.CV

open Real MeasureTheory
noncomputable section

/-- Pull the two-mode vacuum back by the inverse squeeze of determinant one. -/
theorem squeeze_pullback (r x y : ℝ) :
    psi r x y = psi 0 (cosh r * x - sinh r * y) (cosh r * y - sinh r * x) := by
  simp only [psi, quad, A, B, mul_zero, cosh_zero, sinh_zero, cosh_two_mul, sinh_two_mul]
  ring_nf

/-- Complete a square in the second coordinate. The remaining precision
in the first coordinate is the reciprocal of A. -/
theorem complete_square (r x y : ℝ) :
    quad r x y = x^2 / A r + A r * (y - B r / A r * x)^2 := by
  have h := (A_pos r).ne'
  unfold quad
  field_simp
  linear_combination x^2 * det r

private def Evaluates (f : ℝ → ℝ → ℝ) (z : ℝ) : Prop :=
  ((∀ x, Integrable (f x)) ∧ Integrable (fun x => ∫ y, f x y)) ∧
    (∫ x, ∫ y, f x y) = z

private theorem shift_integral (u a : ℝ) :
    (∫ x : ℝ, exp (-u * (x-a)^2)) = √(π / u) := by
  rw [integral_sub_right_eq_self (fun z : ℝ => exp (-u * z^2)) a, integral_gaussian]

-- The centre of the inner Gaussian can depend on the outer coordinate.
private theorem evaluate {r u : ℝ} (hu : 0 < u) (a c : ℝ) (b : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (h : ∀ x y, f x y =
      π⁻¹ * c * exp (-u * (x-a)^2) * exp (-A r * (y - b x)^2)) :
    Evaluates f (π⁻¹ * c * √(π / u) * √(π / A r)) := by
  have inner (x : ℝ) :
      (∫ y, f x y) = π⁻¹ * c * exp (-u * (x-a)^2) * √(π / A r) := by
    simp_rw [h, integral_const_mul, shift_integral]
  refine ⟨⟨fun x => ?_, ?_⟩, ?_⟩
  · change Integrable (fun y => f x y)
    simp_rw [h]
    exact ((integrable_exp_neg_mul_sq (A_pos r)).comp_sub_right (b x)).const_mul _
  · simp_rw [inner]
    exact (((integrable_exp_neg_mul_sq hu).comp_sub_right a).const_mul _).mul_const _
  · simp_rw [inner]
    rw [integral_mul_const, integral_const_mul, shift_integral]

private theorem product (r x y z w : ℝ) :
    psi r x y * psi r z w = π⁻¹ * exp (-quad r x y / 2 - quad r z w / 2) := by
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add]
  unfold psi
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt pi_pos.le]

private theorem both (r a b : ℝ) :
    Evaluates (fun x y => psi r x y * psi r (2*a-x) (2*b-y)) (joint r a b) := by
  have h := A_pos r
  have hs : √(π / (A r)⁻¹) * √(π / A r) = π := by
    rw [← sqrt_mul (by positivity), show π / (A r)⁻¹ * (π / A r) = π^2 by field_simp,
      sqrt_sq pi_pos.le]
  have ht : π⁻¹ * joint r a b * √(π / (A r)⁻¹) * √(π / A r) = joint r a b := by
    rw [mul_assoc, hs]
    field_simp
  refine ht ▸ evaluate (r := r) (inv_pos.mpr h) a (joint r a b)
    (fun x => b + B r / A r * (x-a)) _ ?_
  intro x y
  rw [product, joint, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  have he := complete_square r (x-a) (y-b)
  unfold quad at *
  congr 2
  linear_combination -he

private theorem single (r a u : ℝ) (f : ℝ → ℝ → ℝ)
    (v : ℝ) (h : ∀ x y, f x y =
      π⁻¹ * exp (-a^2 / A r) * exp (-A r * (x-u)^2) * exp (-A r * (y-v)^2)) :
    Evaluates f (marginal r a) := by
  have hp := A_pos r
  have he := evaluate (r := r) hp u (exp (-a^2 / A r)) (fun _ => v) f h
  rw [mul_assoc, mul_self_sqrt (by positivity),
    show π⁻¹ * exp (-a^2 / A r) * (π / A r) = marginal r a by
      unfold marginal
      field_simp] at he
  exact he

private theorem first (r a : ℝ) :
    Evaluates (fun x y => psi r x y * psi r (2*a-x) y) (marginal r a) := by
  apply single r a a _ (B r / A r * a)
  intro x y
  rw [product, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  have he := complete_square r a y
  unfold quad at *
  congr 2
  linear_combination -he

private theorem second (r b : ℝ) :
    Evaluates (fun x y => psi r x y * psi r x (2*b-y)) (marginal r b) := by
  apply single r b (B r / A r * b) _ b
  intro x y
  rw [product, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  have he := complete_square r b x
  unfold quad at *
  congr 2
  linear_combination -he

private theorem density (r : ℝ) :
    Evaluates (fun x y => psi r x y * psi r x y) 1 := by
  have h := both r 0 0
  have he (x y : ℝ) : psi r (-x) (-y) = psi r x y := by
    unfold psi quad
    ring_nf
  simpa only [mul_zero, zero_sub, he, joint, quad, zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero, sub_zero, neg_zero, exp_zero] using h

theorem normal_integrable (r : ℝ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => psi r x y * psi r x y)) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ, psi r x y * psi r x y) :=
  (density r).1

/-- The position density integrates to one for every finite squeeze. -/
theorem normal (r : ℝ) : (∫ x : ℝ, ∫ y : ℝ, psi r x y * psi r x y) = 1 :=
  (density r).2

theorem joint_integrable (r a b : ℝ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => psi r x y * psi r (2*a-x) (2*b-y))) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ, psi r x y * psi r (2*a-x) (2*b-y)) :=
  (both r a b).1

/-- Reflecting both arms gives the joint parity expectation. -/
theorem joint_overlap (r a b : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, psi r x y * psi r (2*a-x) (2*b-y)) = joint r a b :=
  (both r a b).2

theorem left_integrable (r a : ℝ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => psi r x y * psi r (2*a-x) y)) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ, psi r x y * psi r (2*a-x) y) :=
  (first r a).1

/-- Reflect only the first arm, integrating over all positions on the second. -/
theorem left_overlap (r a : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, psi r x y * psi r (2*a-x) y) = marginal r a :=
  (first r a).2

theorem right_integrable (r b : ℝ) :
    (∀ x : ℝ, Integrable (fun y : ℝ => psi r x y * psi r x (2*b-y))) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ, psi r x y * psi r x (2*b-y)) :=
  (second r b).1

/-- Reflect only the second arm, integrating over all positions on the first. -/
theorem right_overlap (r b : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, psi r x y * psi r x (2*b-y)) = marginal r b :=
  (second r b).2

end
end PhyslibQuantumOptics.CV
