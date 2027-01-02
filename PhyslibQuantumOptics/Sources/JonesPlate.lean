/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.Eberhard

/-!
# Jones analysers for two orthogonal photon modes

A polarising beam splitter routes horizontal and vertical amplitudes to
ports zero and one. A retarder first resolves the input along its fast and
slow axes, delays the slow component, then returns to the lab basis.
Port zero is positive. Overall phases of the output rows are immaterial
for detection in these ports.

* `quarter_twice` composes two quarter-wave plates on the same axes.
* `half_matrix` gives the analyser at twice the half-wave plate angle.
* `circular` resolves the two circular components using a quarter-wave
  plate and a half-wave plate before the splitter.
* `slope` implements the real analysers used in the Eberhard family.

The input is a single photon in two orthogonal modes. The elements
are lossless and monochromatic.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open Matrix Complex ComplexConjugate
open Real (pi)

noncomputable section

/-- Jones matrix with output index first. -/
abbrev Jones := Matrix (Fin 2) (Fin 2) ℂ

/-- Resolve lab amplitudes along an axis and its positive quarter turn. -/
def axes (θ : ℝ) : BeamSplitter :=
  ⟨⟨!![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      first | linear_combination h | ring⟩⟩

/-- A relative phase on the second component. -/
def delay (δ : ℝ) : BeamSplitter :=
  ⟨⟨!![(1 : ℂ), 0; 0, Complex.exp (δ * I)], by
    have h : conj (Complex.exp (δ * I)) * Complex.exp (δ * I) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, mul_comm _ (conj _), h]⟩⟩

/-- The element on the right acts first. -/
def cascade (L R : BeamSplitter) : BeamSplitter := ⟨L.U * R.U⟩

/-- Multiplication in propagation order gives the matrix of the cascade. -/
theorem cascade_matrix (L R : BeamSplitter) :
    ((cascade L R).U : Jones) = (L.U : Jones) * R.U := rfl

/-- Fast axis θ, retardance δ. -/
def plate (θ δ : ℝ) : BeamSplitter :=
  cascade (axes (-θ)) (cascade (delay δ) (axes θ))

/-- Half-wave plate at axis θ. -/
def half (θ : ℝ) : BeamSplitter := plate θ pi

/-- Quarter-wave plate at axis θ. -/
def quarter (θ : ℝ) : BeamSplitter := plate θ (pi / 2)

private theorem axes_cancel (θ : ℝ) : ((axes θ).U : Jones) * (axes (-θ)).U = 1 := by
  have e : ((axes (-θ)).U : Jones) = star ((axes θ).U : Jones) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axes, Matrix.star_apply, -Complex.ofReal_sin, -Complex.ofReal_cos]
  rw [e]
  exact (axes θ).mul_star_self

/-- Retardances add when the axes coincide. -/
theorem plate_add (θ δ ε : ℝ) :
    ((cascade (plate θ δ) (plate θ ε)).U : Jones) = (plate θ (δ + ε)).U := by
  have e : ((delay (δ + ε)).U : Jones) = ((delay δ).U : Jones) * (delay ε).U := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [delay, add_mul, Complex.exp_add]
  simp only [plate, cascade_matrix, e, mul_assoc]
  rw [← mul_assoc ((axes θ).U : Jones), axes_cancel, one_mul]

/-- Two quarter-wave plates with the same axes act as a half-wave plate. -/
theorem quarter_twice (θ : ℝ) :
    ((cascade (quarter θ) (quarter θ)).U : Jones) = (half θ).U := by
  rw [quarter, plate_add, add_halves, half]

/-- The first row is the projection along 2θ. -/
theorem half_matrix (θ : ℝ) :
    ((half θ).U : Jones) = !![(Real.cos (2 * θ) : ℂ), (Real.sin (2 * θ) : ℂ);
      (Real.sin (2 * θ) : ℂ), -(Real.cos (2 * θ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [half, plate, cascade_matrix, axes, delay, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.exp_pi_mul_I, Real.cos_two_mul', Real.sin_two_mul] <;> ring

/-- Horizontal and vertical ports of the fixed polarising splitter,
preceded by a half-wave plate. The analyser angle is α. -/
def pbs (α : ℝ) : BeamSplitter := half (α / 2)

/-- The two rows resolve the incident field along the selected axis and its orthogonal axis. -/
theorem pbs_matrix (α : ℝ) :
    ((pbs α).U : Jones) = !![(Real.cos α : ℂ), (Real.sin α : ℂ);
      (Real.sin α : ℂ), -(Real.cos α : ℂ)] := by
  rw [pbs, half_matrix, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- A quarter-wave plate followed by a diagonal analyser resolves
(H + iV)/√2 and (H − iV)/√2 as output amplitudes. -/
theorem circular :
    ((cascade (pbs (pi / 4)) (quarter 0)).U : Jones) =
      ((Real.sqrt 2 : ℂ) / 2) • !![1, I; 1, -I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cascade_matrix, pbs_matrix, quarter, plate, axes, delay,
      Matrix.mul_apply, Fin.sum_univ_two, Real.sin_pi_div_four, Real.cos_pi_div_four,
      Complex.exp_pi_div_two_mul_I]

/-- A phase reversal on the second output makes the amplitude convention
identical to the analyser of slope t in the Eberhard construction. -/
theorem slope (t : ℝ) :
    ((cascade (delay pi) (pbs (Real.arctan t))).U : Jones) = (Eberhard.analyser t).U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cascade_matrix, pbs_matrix, delay, Eberhard.analyser,
      Matrix.mul_apply, Fin.sum_univ_two, Real.sin_arctan, Real.cos_arctan,
      Complex.exp_pi_mul_I, div_eq_mul_inv] <;> ring

end
end PhyslibQuantumOptics.PhotonCHSH
