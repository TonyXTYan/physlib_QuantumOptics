/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.GaussianPair
import PhyslibQuantumOptics.Sources.HomodynePair
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Homodyne characteristic function from the squeezed wavefunction

In the position representation, a Weyl operator translates both coordinates
and multiplies by the complex phase at the midpoint. Evaluating its overlap
with the state gives the same spectrum as the squeezed Gaussian sample.
The bridge to an analogue detector assumes that each pair of readings has
the Weyl characteristic function of the corresponding quadratures.
-/

namespace PhyslibQuantumOptics.Homodyne

open MeasureTheory CV
open Complex (I)
noncomputable section

/-- Midpoint form of the two-mode Weyl overlap. The amplitude here is real.
The frequencies t and s multiply positions, and u and v are translations. -/
def weyl (r t s u v : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ, (↑(psi r (x-u/2) (y-v/2) * psi r (x+u/2) (y+v/2)) : ℂ) *
    Complex.exp ((↑(t*x + s*y) : ℂ) * I)

private def packet (a t x : ℝ) : ℂ :=
  Complex.exp (I * t * x) * Complex.exp (-(a:ℂ) * (x:ℂ)^2)

private theorem packet_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ x, packet a t x) =
      (Real.exp (-t^2/(4*a)) : ℂ) * (∫ x, packet a 0 x) := by
  have h : 0 < (a:ℂ).re := ha
  unfold packet
  rw [fourierIntegral_gaussian h, fourierIntegral_gaussian h, Complex.ofReal_exp]
  push_cast
  simp [mul_comm]

private theorem displaced (r x y u v : ℝ) :
    psi r (x-u/2) (y-v/2) * psi r (x+u/2) (y+v/2) =
      (Real.sqrt Real.pi)⁻¹ ^ 2 * Real.exp (-quad r u v/4) * Real.exp (-quad r x y) := by
  unfold psi quad
  rw [mul_mul_mul_comm, ← Real.exp_add, ← sq, mul_assoc ((Real.sqrt Real.pi)⁻¹ ^ 2), ← Real.exp_add]
  ring_nf

private theorem split (r x y t s u v : ℝ) :
    (↑(psi r (x-u/2) (y-v/2) * psi r (x+u/2) (y+v/2)) : ℂ) *
      Complex.exp ((↑(t*x + s*y) : ℂ) * I) =
    (↑((Real.sqrt Real.pi)⁻¹ ^ 2 * Real.exp (-quad r u v/4)) : ℂ) *
      packet (A r)⁻¹ (t+s*B r / A r) x *
      packet (A r) s (y - B r / A r * x) := by
  rw [displaced, complete_square r x y, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
    mul_assoc]
  unfold packet
  simp only [← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem separated (r t s u v : ℝ) :
    weyl r t s u v =
      (↑((Real.sqrt Real.pi)⁻¹ ^ 2 * Real.exp (-quad r u v/4)) : ℂ) *
        (∫ x, packet (A r)⁻¹ (t+s*B r / A r) x) * (∫ y, packet (A r) s y) := by
  unfold weyl
  simp_rw [split, integral_const_mul, integral_sub_right_eq_self (packet (A r) s),
    integral_mul_const, integral_const_mul]

private theorem vacuum_entry (r : ℝ) :
    (↑((Real.sqrt Real.pi)⁻¹ ^ 2) : ℂ) *
      (∫ x, packet (A r)⁻¹ 0 x) * (∫ y, packet (A r) 0 y) = 1 := by
  have h := separated r 0 0 0 0
  simpa [weyl, quad, ← Complex.ofReal_mul, integral_complex_ofReal, normal] using h.symm

private theorem squares (r t s : ℝ) :
    -(t+s*B r/A r)^2 / (4*(A r)⁻¹) + -s^2 / (4*A r) =
    -(A r*(t^2+s^2) + 2*B r*t*s)/4 := by
  have h := (A_pos r).ne'
  field_simp
  linear_combination s^2 * det r

/-- Weyl overlap at all four real arguments. -/
theorem weyl_eq (r t s u v : ℝ) :
    weyl r t s u v =
      (Real.exp (-(A r*(t^2+s^2) + 2*B r*t*s + quad r u v)/4) : ℂ) := by
  rw [separated, packet_integral (inv_pos.mpr (A_pos r)), packet_integral (A_pos r)]
  have h : -(A r*(t^2+s^2) + 2*B r*t*s + quad r u v)/4 =
      -quad r u v/4 + (-(t+s*B r/A r)^2 / (4*(A r)⁻¹) + -s^2 / (4*A r)) := by
    rw [squares]
    ring
  rw [h, Real.exp_add, Real.exp_add]
  push_cast
  have hn := vacuum_entry r
  push_cast at hn
  rw [← mul_one (Complex.exp _ * (Complex.exp _ * Complex.exp _)), ← hn]
  ring

/-- The Gaussian sample reproduces the Weyl overlap at every pair of
homodyne phases. Each rotation has position coefficient cos and momentum
coefficient sin. -/
theorem weyl_spectrum (r θ φ t s : ℝ) :
    weyl r (t*Real.cos θ) (s*Real.cos φ) (t*Real.sin θ) (s*Real.sin φ) =
      transform (law r θ φ) t s := by
  rw [spectrum, weyl_eq, quad, Real.cos_add]
  congr 2
  linear_combination
    -A r * t^2 / 4 * Real.cos_sq_add_sin_sq θ +
    -A r * s^2 / 4 * Real.cos_sq_add_sin_sq φ

/-- Ideal homodyne calibration, stated entirely in terms of the measured
law and the source amplitude. -/
def Reads (r θ φ : ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ t s, transform ν t s =
    weyl r (t*Real.cos θ) (s*Real.cos φ) (t*Real.sin θ) (s*Real.sin φ)

/-- There is exactly one calibrated law and the explicit sample realises it. -/
theorem reads_iff {r θ φ : ℝ} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] :
    Reads r θ φ ν ↔ ν = law r θ φ := by
  constructor
  · intro h
    apply law_unique
    intro t s
    rw [h, weyl_spectrum, spectrum]
  · rintro rfl t s
    exact (weyl_spectrum ..).symm

end
end PhyslibQuantumOptics.Homodyne
