/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous variables of a squeezed pair

Use oscillator length one and vacuum quadrature variance 1/2. The pump
phase is zero. The coordinates x and y refer to the two stations. A
displacement a denotes the centre of a reflection x ↦ 2a − x, in these
same position units. The Gaussian kernels below will be obtained as
overlaps of the normalised wavefunction with its reflections.
-/

namespace PhyslibQuantumOptics.CV

noncomputable section

/-- Twice the variance of either individual quadrature. -/
def A (r : ℝ) := Real.cosh (2*r)

/-- Twice the covariance of the position quadratures. -/
def B (r : ℝ) := Real.sinh (2*r)

theorem det (r : ℝ) : A r ^ 2 - B r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _

theorem A_pos (r : ℝ) : 0 < A r := Real.cosh_pos _

theorem one_le_A (r : ℝ) : 1 ≤ A r := Real.one_le_cosh _

/-- Position quadratic form of the real two-mode squeezed state. -/
def quad (r x y : ℝ) := A r * (x^2 + y^2) - 2 * B r * x * y

/-- Position amplitude of the phase-zero source. -/
def psi (r x y : ℝ) :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-quad r x y / 2)

/-- Correlation kernel for two displaced reflections. -/
def joint (r a b : ℝ) := Real.exp (-quad r a b)

/-- Single-arm parity kernel. -/
def marginal (r a : ℝ) := (A r)⁻¹ * Real.exp (-a^2 / A r)

/-- The two normal coordinates squeeze in opposite directions. -/
theorem diagonal (r x y : ℝ) :
    quad r x y = (Real.exp (2*r) * (x-y)^2 + Real.exp (-(2*r)) * (x+y)^2) / 2 := by
  rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
  unfold quad A B
  ring

theorem quad_nonneg (r x y : ℝ) : 0 ≤ quad r x y := by
  rw [diagonal]
  positivity

theorem joint_mem (r a b : ℝ) : joint r a b ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (quad_nonneg ..))⟩

end
end PhyslibQuantumOptics.CV
