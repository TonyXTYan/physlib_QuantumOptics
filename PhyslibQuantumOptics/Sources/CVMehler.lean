/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource
import PhyslibQuantumOptics.Sources.SqueezedVacuum
import PhyslibQuantumMechanics.OneDimension.MehlerKernel

/-!
# From the pair creation Hamiltonian to the position wavefunction

The phase-zero solution in the number basis has only equal occupation
numbers. At oscillator length one its Hermite series sums pointwise to
the real Gaussian used by the continuous-variable measurements. The
factor 1/cosh r cancels the prefactor of the Mehler sum.
-/

namespace PhyslibQuantumOptics.CV

open PhyslibQuantumMechanics.Oscillator Real

private theorem ratio (r : ℝ) :
    (1 + tanh r) / (1 - tanh r) = exp (2*r) := by
  have hc := cosh_pos r
  rw [tanh_eq_sinh_div_cosh, show
    (1 + sinh r / cosh r) / (1 - sinh r / cosh r) =
    (cosh r + sinh r) / (cosh r - sinh r) by
      rw [← div_self hc.ne']
      rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hc.ne']]
  rw [cosh_add_sinh, cosh_sub_sinh, ← exp_sub]
  ring_nf

/-- The summation kernel with the physical vacuum coefficient. -/
theorem mehler_eq (r x y : ℝ) :
    (cosh r)⁻¹ * mehler 1 (tanh r) x y = psi r x y := by
  have hneg : (1 - tanh r) / (1 + tanh r) = exp (-(2*r)) := by
    rw [exp_neg, ← ratio, inv_div]
  unfold mehler psi
  rw [ratio, hneg, diagonal, tanh_sq_eq, sqrt_mul pi_pos.le,
    sqrt_div (by norm_num), sqrt_one, sqrt_sq (cosh_pos r).le]
  have hp := pi_pos
  have hc := cosh_pos r
  rw [show -(exp (-(2 * r)) * (x + y)^2 + exp (2*r) * (x-y)^2) / (4 * (1:ℝ)^2) =
      -((exp (2*r) * (x-y)^2 + exp (-(2*r)) * (x+y)^2)/2)/2 by ring]
  field_simp

/-- Position amplitude from the actual diagonal coefficients of the
two-mode squeezed vacuum at pump phase zero. -/
theorem position_series (r x y : ℝ) :
    HasSum (fun n : ℕ => tmsv r 1 (norm_one) (n,n) *
      (↑(hermiteWave 1 n x * hermiteWave 1 n y) : ℂ)) (psi r x y : ℂ) := by
  have ht := (sq_lt_one_iff_abs_lt_one _).mp (tanh_sq_lt_one r)
  have h := (hasSum_hermiteWave (ξ := 1) one_pos ht x y).mul_left (cosh r)⁻¹
  rw [mehler_eq] at h
  convert Complex.hasSum_ofReal.mpr h using 1
  funext n
  change tmsvFun r 1 (n,n) * _ = _
  rw [tmsvFun, ite_eq_left rfl]
  simp only [tmsvAmp, one_pow, mul_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv]
  ring

end PhyslibQuantumOptics.CV
