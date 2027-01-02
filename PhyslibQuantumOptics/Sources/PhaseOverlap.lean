/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PhaseKernel
import PhyslibQuantumOptics.Sources.ParityNumber
import PhyslibQuantumOptics.Sources.HomodyneWeyl

/-!
# Reflections about arbitrary phase-space centres

In the position representation a displaced parity performs a reflection
about the position centre and supplies a phase from the momentum centre.
The squared operation is the identity. The Gaussian overlaps below
derive both one-arm means and the joint expectation for complex settings.
The conjugation on the bra is redundant because the source is real.
-/

namespace PhyslibQuantumOptics.CV.Phase

open MeasureTheory
open Complex (I)
noncomputable section

/-- Phase multiplying a reflection of x about the position centre a.re.
The imaginary part is the momentum displacement in oscillator units. -/
def kick (a : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((↑(2*a.im*(x-a.re)) : ℂ) * I)

theorem kick_norm (a : ℂ) (x : ℝ) : ‖kick a x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A second reflection cancels the phase of the first. -/
theorem kick_twice (a : ℂ) (x : ℝ) : kick a x * kick a (2*a.re-x) = 1 := by
  unfold kick
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show 2*a.im*(x-a.re) + 2*a.im*(2*a.re-x-a.re) = 0 by ring]
  simp

/-- Displace a number level in both position and momentum. The
choice of overall phase is immaterial. -/
def level (a : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((↑(a.im*x) : ℂ) * I) * Parity.level a.re n x

/-- On each displaced number state the modulated reflection reads the
same parity as a number measurement after undoing the displacement. -/
theorem level_reflect (a : ℂ) (n : ℕ) (x : ℝ) :
    kick a x * level a n (2*a.re-x) = (-1:ℂ)^n * level a n x := by
  unfold level kick
  rw [Parity.level_reflect, Parity.number_sign, ← mul_assoc, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, show 2*a.im*(x-a.re)+a.im*(2*a.re-x) = a.im*x by ring]
  push_cast
  ring

private def packet (r t x : ℝ) : ℂ :=
  Complex.exp (I * (↑(2*t) : ℂ) * x) * Complex.exp (-(A r : ℂ) * (x : ℂ)^2)

private theorem packet_integral (r t : ℝ) :
    (∫ x, packet r t x) =
      (Real.exp (-t^2 / A r) : ℂ) * (∫ x, packet r 0 x) := by
  have ha : 0 < (A r : ℂ).re := A_pos r
  unfold packet
  rw [fourierIntegral_gaussian ha, fourierIntegral_gaussian ha, Complex.ofReal_exp]
  push_cast
  simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div,
    Complex.exp_zero, mul_one]
  rw [mul_comm (Complex.exp _)]
  congr 2
  ring

private theorem packet_eq (r : ℝ) (a : ℂ) (x : ℝ) :
    (Real.exp (-(A r) * (x-a.re)^2) : ℂ) * kick a x =
      packet r a.im (x-a.re) := by
  rw [Complex.ofReal_exp, mul_comm]
  unfold packet kick
  push_cast
  ring_nf

private theorem left_factor (r a x y : ℝ) :
    psi r x y * psi r (2*a-x) y =
      psi r a y * psi r a y * Real.exp (-(A r) * (x-a)^2) := by
  unfold psi quad
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt Real.pi)⁻¹ _ (Real.sqrt Real.pi)⁻¹,
    mul_assoc (_ * _) _ (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

private theorem right_factor (r b x y : ℝ) :
    psi r x y * psi r x (2*b-y) =
      psi r x b * psi r x b * Real.exp (-(A r) * (y-b)^2) := by
  have swap (u v : ℝ) : psi r u v = psi r v u := by unfold psi quad; ring_nf
  rw [swap x y, swap x (2*b-y), swap x b, left_factor]

private theorem radial_marginal (r : ℝ) (a : ℂ) :
    Real.exp (-a.im^2 / A r) * CV.marginal r a.re = marginal r a := by
  rw [marginal, CV.marginal, CV.marginal, mul_left_comm, ← Real.exp_add,
    Complex.sq_norm, Complex.normSq_apply]
  ring_nf

private theorem left_split (r : ℝ) (a : ℂ) :
    (∫ x : ℝ, ∫ y : ℝ, (↑(psi r x y * psi r (2*a.re-x) y) : ℂ) * kick a x) =
      (∫ y : ℝ, (↑(psi r a.re y * psi r a.re y) : ℂ)) * (∫ x, packet r a.im x) := by
  simp_rw [left_factor, Complex.ofReal_mul (_ * _) (Real.exp _), mul_assoc, packet_eq,
    integral_mul_const, integral_const_mul, integral_sub_right_eq_self (packet r a.im)]

private theorem right_split (r : ℝ) (b : ℂ) :
    (∫ x : ℝ, ∫ y : ℝ, (↑(psi r x y * psi r x (2*b.re-y)) : ℂ) * kick b y) =
      (∫ x : ℝ, (↑(psi r x b.re * psi r x b.re) : ℂ)) * (∫ y, packet r b.im y) := by
  simp_rw [right_factor, Complex.ofReal_mul (_ * _) (Real.exp _), mul_assoc, packet_eq,
    integral_const_mul, integral_sub_right_eq_self (packet r b.im), integral_mul_const]

/-- First displaced parity, with no operation on the second mode. -/
theorem left_overlap (r : ℝ) (a : ℂ) :
    (∫ x : ℝ, ∫ y : ℝ, (↑(psi r x y * psi r (2*a.re-x) y) : ℂ) * kick a x) =
      (marginal r a : ℂ) := by
  have hz := left_split r (a.re : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im, kick, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, integral_complex_ofReal, CV.left_overlap] at hz
  rw [left_split, packet_integral, mul_left_comm, integral_complex_ofReal, ← hz,
    ← Complex.ofReal_mul, radial_marginal]

/-- Second displaced parity, with no operation on the first mode. -/
theorem right_overlap (r : ℝ) (b : ℂ) :
    (∫ x : ℝ, ∫ y : ℝ, (↑(psi r x y * psi r x (2*b.re-y)) : ℂ) * kick b y) =
      (marginal r b : ℂ) := by
  have hz := right_split r (b.re : ℂ)
  simp only [Complex.ofReal_re, Complex.ofReal_im, kick, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, integral_complex_ofReal, CV.right_overlap] at hz
  rw [right_split, packet_integral, mul_left_comm, integral_complex_ofReal, ← hz,
    ← Complex.ofReal_mul, radial_marginal]

private def integrand (r t s x y : ℝ) : ℂ :=
  (↑(psi r x y * psi r x y) : ℂ) * Complex.exp ((↑(t*x + s*y) : ℂ) * I)

private theorem joint_factor (r : ℝ) (a b : ℂ) (x y : ℝ) :
    (↑(psi r x y * psi r (2*a.re-x) (2*b.re-y)) : ℂ) * kick a x * kick b y =
      (↑(CV.joint r a.re b.re) : ℂ) * integrand r (2*a.im) (2*b.im) (x-a.re) (y-b.re) := by
  have h : psi r x y * psi r (2*a.re-x) (2*b.re-y) =
      CV.joint r a.re b.re * (psi r (x-a.re) (y-b.re) * psi r (x-a.re) (y-b.re)) := by
    unfold psi CV.joint quad
    simp only [mul_mul_mul_comm (Real.sqrt Real.pi)⁻¹ _ (Real.sqrt Real.pi)⁻¹]
    rw [mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [h, Complex.ofReal_mul, mul_assoc, mul_assoc]
  unfold integrand kick
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]

private theorem transformed (r t s : ℝ) :
    (∫ x, ∫ y, integrand r (2*t) (2*s) x y) = (CV.joint r t (-s) : ℂ) := by
  have he := Homodyne.weyl_eq r (2*t) (2*s) 0 0
  simp only [Homodyne.weyl, zero_div, sub_zero, add_zero] at he
  unfold integrand
  rw [he, CV.joint]
  unfold quad
  ring_nf

/-- The joint overlap factors into position and momentum kernels. The
second momentum appears with opposite sign to the second position. -/
theorem joint_overlap (r : ℝ) (a b : ℂ) :
    (∫ x : ℝ, ∫ y : ℝ, (↑(psi r x y * psi r (2*a.re-x) (2*b.re-y)) : ℂ)
      * kick a x * kick b y) = (joint r a b : ℂ) := by
  simp_rw [joint_factor, integral_const_mul,
    integral_sub_right_eq_self (integrand r (2*a.im) (2*b.im) _)]
  rw [integral_sub_right_eq_self (fun x => ∫ y, integrand r (2*a.im) (2*b.im) x y) a.re,
    transformed, joint, Complex.ofReal_mul]

end
end PhyslibQuantumOptics.CV.Phase
