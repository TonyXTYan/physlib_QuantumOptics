/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.HomodyneBell

/-!
# Independent quadrature controls and unequal efficiencies

When the phases sum to a right angle modulo π, the two analogue
readings are independent for every squeezing. Sign binning then gives a
uniform table. If each arm independently loses a reading and reports
−1 on loss, the four probabilities can still be computed exactly.
-/

namespace PhyslibQuantumOptics.Homodyne

open MeasureTheory ProbabilityTheory PhyslibQuantumMechanics CV
open scoped NNReal
noncomputable section

/-- Single-mode output variance. -/
def variance (r : ℝ) : ℝ≥0 := ⟨A r / 2, div_nonneg (A_pos r).le (by norm_num)⟩

theorem variance_pos (r : ℝ) : 0 < variance r :=
  show 0 < A r / 2 from div_pos (A_pos r) (by norm_num)

private theorem independent_transform (v : ℝ≥0) (t s : ℝ) :
    transform ((gaussianReal 0 v).prod (gaussianReal 0 v)) t s =
      (Real.exp (-v*t^2/2 - v*s^2/2) : ℂ) := by
  let f (a z : ℝ) := Complex.exp ((a:ℂ)*z*Complex.I)
  simp only [transform, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_prod_mul (f t) (f s)]
  dsimp only [f]
  simp only [← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- At zero cross covariance the full law is the product of two Gaussians. -/
theorem independent {r θ φ : ℝ} (h : B r * Real.cos (θ+φ) = 0) :
    law r θ φ = (gaussianReal 0 (variance r)).prod (gaussianReal 0 (variance r)) := by
  symm
  apply law_unique
  intro t s
  rw [independent_transform, mul_assoc 2 (B r), h]
  congr 2
  change -(A r/2) * t^2/2 - A r/2 * s^2/2 = _
  ring

private theorem sign_le (x a : Bool) (z : ℝ) : ‖signBin.mass x a z‖ ≤ 1 := by
  by_cases h : 0 ≤ z <;> cases a <;> simp [signBin, threshold, h]

private theorem sign_integrable (v : ℝ≥0) (x a : Bool) :
    Integrable (signBin.mass x a) (gaussianReal 0 v) :=
  (integrable_const (1:ℝ)).mono' (signBin.measurable x a).aestronglyMeasurable
    (Filter.Eventually.of_forall (sign_le x a))

/-- A centred Gaussian with positive variance assigns equal probability
to the sign bins. The tie rule affects a set of measure zero. -/
theorem sign_balanced {v : ℝ≥0} (hv : 0 < v) (x a : Bool) :
    (∫ z, signBin.mass x a z ∂gaussianReal 0 v) = 1/2 := by
  let μ := gaussianReal 0 v
  have hsym : μ.map (fun z => -z) = μ := by simp [μ, gaussianReal_map_neg]
  have hmeas := (signBin.measurable x a).comp measurable_neg
  have hsymm : (∫ z, signBin.mass x a (-z) ∂μ) = ∫ z, signBin.mass x a z ∂μ := by
    rw [← integral_map measurable_neg.aemeasurable
      (signBin.measurable x a).aestronglyMeasurable, hsym]
  have hi : Integrable (fun z => signBin.mass x a (-z)) μ :=
    (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sign_le x a (-z))
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv.ne'
  have hne : ∀ᵐ z ∂μ, z ≠ (0:ℝ) := by
    rw [ae_iff]
    simp
  have hs : (∫ z, signBin.mass x a z + signBin.mass x a (-z) ∂μ) = 1 := by
    have he : ∀ᵐ z ∂μ, signBin.mass x a z + signBin.mass x a (-z) = (1:ℝ) := by
      filter_upwards [hne] with z hz
      rcases lt_or_gt_of_ne hz with h | h <;> cases a <;>
        simp [signBin, threshold, not_le.mpr h, h.le]
    rw [integral_congr_ae he]
    simp [μ]
  rw [integral_add (sign_integrable v x a) hi, hsymm] at hs
  change (∫ z, signBin.mass x a z ∂μ) = _
  linarith

/-- At orthogonal phases, each setting-conditioned cell is exactly 1/4. -/
theorem orthogonal_cell (r : ℝ) (θ φ : Bool → ℝ) (x y : Bool)
    (h : B r * Real.cos (θ x + φ y) = 0) (a b : Bool) :
    table r θ φ signBin signBin x y a b = 1/4 := by
  dsimp only [table, binned]
  rw [independent h, integral_prod_mul (signBin.mass x a) (signBin.mass y b),
    sign_balanced (variance_pos _), sign_balanced (variance_pos _)]
  norm_num

/-- Sign probabilities when a failed detector reports −1. -/
def lostSign (e : ℝ) (a : Bool) : ℝ := if a then 1 - e/2 else e/2

private theorem lostSign_mean (η : Bool → Set.Icc (0:ℝ) 1)
    {v : ℝ≥0} (hv : 0 < v) (x a : Bool) :
    (∫ z, (inefficient η signBin).mass x a z ∂gaussianReal 0 v) = lostSign (η x) a := by
  simp only [inefficient]
  rw [integral_add ((sign_integrable v x a).const_mul _) (integrable_const _),
    integral_const_mul, sign_balanced hv]
  cases a <;> simp [lostSign] <;> ring

/-- Unequal efficiencies may also depend on the local setting. -/
theorem loss_cell (r : ℝ) (θ φ : Bool → ℝ) (η κ : Bool → Set.Icc (0:ℝ) 1)
    (x y : Bool) (h : B r * Real.cos (θ x + φ y) = 0) (a b : Bool) :
    table r θ φ (inefficient η signBin) (inefficient κ signBin) x y a b =
      lostSign (η x) a * lostSign (κ y) b := by
  dsimp only [table, binned]
  rw [independent h, integral_prod_mul ((inefficient η signBin).mass x a)
    ((inefficient κ signBin).mass y b),
    lostSign_mean _ (variance_pos _), lostSign_mean _ (variance_pos _)]

/-- For setting-independent efficiencies and orthogonal phase sums,
only the product of the two loss biases contributes to the score. -/
theorem loss_score (r : ℝ) (θ φ : Bool → ℝ) (η κ : Set.Icc (0:ℝ) 1)
    (h : ∀ x y, B r * Real.cos (θ x + φ y) = 0) (x y : Bool) :
    Fine.score (table r θ φ (inefficient (fun _ => η) signBin)
      (inefficient (fun _ => κ) signBin)) x y = 2 * (1 - η.val) * (1 - κ.val) := by
  simp only [Fine.score, Fine.corr, loss_cell r θ φ _ _ _ _ (h _ _), lostSign,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- One position and one momentum measurement, 90% and 80% efficient.
The score 1/25 is a loss bias even at nonzero squeezing. -/
theorem orthogonal_example (r : ℝ) :
    Fine.score (table r (fun _ => 0) (fun _ => Real.pi / 2)
      (inefficient (fun _ => ⟨0.90, by norm_num⟩) signBin)
      (inefficient (fun _ => ⟨0.80, by norm_num⟩) signBin)) false false = 1/25 := by
  rw [loss_score _ _ _ _ _ (by intro x y; simp [Real.cos_pi_div_two])]
  norm_num

end
end PhyslibQuantumOptics.Homodyne
