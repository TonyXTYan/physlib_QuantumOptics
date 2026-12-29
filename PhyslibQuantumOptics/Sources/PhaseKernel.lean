/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource

/-!
# Parity kernels for arbitrary phase-space displacements

The real and imaginary parts give the position and momentum centres in
oscillator units, with no further scale factor. Position correlations
and momentum correlations have opposite signs for the phase-zero pump.
-/

namespace PhyslibQuantumOptics.CV.Phase
noncomputable section

/-- Joint parity kernel. Momentum enters with the second sign reversed. -/
def joint (r : ℝ) (a b : ℂ) : ℝ :=
  CV.joint r a.re b.re * CV.joint r a.im (-b.im)

/-- The reduced thermal state has a rotation-invariant parity kernel. -/
def marginal (r : ℝ) (a : ℂ) : ℝ := CV.marginal r ‖a‖

theorem joint_mem (r : ℝ) (a b : ℂ) : joint r a b ∈ Set.Ioc (0:ℝ) 1 := by
  have h := CV.joint_mem r a.re b.re
  have k := CV.joint_mem r a.im (-b.im)
  exact ⟨mul_pos h.1 k.1, (mul_le_of_le_one_right h.1.le k.2).trans h.2⟩

end
end PhyslibQuantumOptics.CV.Phase
