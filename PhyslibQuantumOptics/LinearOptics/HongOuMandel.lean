/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.LinearOptics.BeamSplitter
import PhyslibQuantumOptics.ModeOverlap.Overlap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hong–Ou–Mandel interference

## Model (assumptions, all explicit)

* **Two photons, first quantised.** A single photon lives in `ℂ² ⊗ ℂ^ι` (port `Fin 2`, internal
  mode `ι`, finite). Two identical bosons: a symmetric amplitude
  `Ψ : (Fin 2 × ι) → (Fin 2 × ι) → ℂ`, `Ψ a b = Ψ b a`.
* **One photon in each input port**, joint internal amplitude `Φ : ι → ι → ℂ`
  (`Φ x y`: port-`0` photon in mode `x`, port-`1` photon in mode `y`); `inputState Φ` is its
  symmetrisation. `Φ` may be entangled (a general pure biphoton).
* **Lossless, mode-independent beam splitter** `B` acting on both photons (`twoPhotonOut`).
* **Coincidence** = one photon in each output port, any internal modes (bucket detectors).

## Results

* `inputState_symm`, `coincProb_inputState` : the input is bosonic and always coincident.
* `coincProb_out` : `P_c = (T² + R²) ‖Φ‖² - 2 R T Re⟪Φ, SΦ⟫`, `S` the swap of the two photons.
* `coincProb_out_balanced` : 50:50 and `‖Φ‖ = 1` ⟹ `P_c = (1 - Re⟪Φ, SΦ⟫) / 2`.
* `swapInner_product` : `Φ = φ₀ ⊗ φ₁` ⟹ `⟪Φ, SΦ⟫ = |⟪φ₀, φ₁⟫|²`.
* `coincProb_product_balanced` : `P_c = (1 - |⟪φ₀, φ₁⟫|²) / 2`.
* `hom_visibility` : dip visibility `(P_dist - P_c) / P_dist = |⟪φ₀, φ₁⟫|² = |𝒪|²`,
  where `P_dist = 1/2` is the coincidence probability of orthogonal (distinguishable) photons.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate

namespace PhyslibQuantumOptics

variable {ι : Type*} [Fintype ι]

/-- Two-photon amplitude on (port, internal mode) pairs. -/
abbrev TwoPhoton (ι : Type*) := (Fin 2 × ι) → (Fin 2 × ι) → ℂ

/-- One photon in each input port with joint internal amplitude `Φ`, symmetrised. -/
noncomputable def inputState (Φ : ι → ι → ℂ) : TwoPhoton ι := fun a b =>
  (Real.sqrt 2 : ℂ)⁻¹ * ((if a.1 = 0 ∧ b.1 = 1 then Φ a.2 b.2 else 0) +
    (if a.1 = 1 ∧ b.1 = 0 then Φ b.2 a.2 else 0))

/-- The beam splitter acting on both photons (identity on internal modes). -/
def twoPhotonOut (B : BeamSplitter) (Ψ : TwoPhoton ι) : TwoPhoton ι := fun a b =>
  ∑ p₁, ∑ p₂, B.e a.1 p₁ * B.e b.1 p₂ * Ψ (p₁, a.2) (p₂, b.2)

/-- Probability of one photon in each port (internal modes summed). -/
noncomputable def coincProb (Ψ : TwoPhoton ι) : ℝ :=
  ∑ x, ∑ y, (normSq (Ψ (0, x) (1, y)) + normSq (Ψ (1, x) (0, y)))

/-- `‖Φ‖² = ∑ |Φ x y|²`. -/
noncomputable def normSqAmp (Φ : ι → ι → ℂ) : ℝ := ∑ x, ∑ y, normSq (Φ x y)

/-- Exchange overlap `⟪Φ, SΦ⟫ = ∑ conj (Φ x y) Φ y x`. -/
noncomputable def swapInner (Φ : ι → ι → ℂ) : ℂ := ∑ x, ∑ y, conj (Φ x y) * Φ y x

omit [Fintype ι] in
theorem inputState_symm (Φ : ι → ι → ℂ) (a b : Fin 2 × ι) :
    inputState Φ a b = inputState Φ b a := by
  obtain ⟨p, x⟩ := a; obtain ⟨q, y⟩ := b
  fin_cases p <;> fin_cases q <;> simp [inputState]

private lemma normSq_inv_sqrt_two : normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Sanity check: the input has one photon in each port with probability `‖Φ‖²`. -/
theorem coincProb_inputState (Φ : ι → ι → ℂ) : coincProb (inputState Φ) = normSqAmp Φ := by
  simp only [coincProb, inputState, Fin.isValue, and_true, zero_ne_one, one_ne_zero,
    and_false, ite_true, ite_false, add_zero, zero_add, map_mul, normSq_inv_sqrt_two,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x y => normSq (Φ y x)), normSqAmp]; ring

omit [Fintype ι] in
/-- Output coincidence amplitude. -/
lemma twoPhotonOut_inputState_01 (B : BeamSplitter) (Φ : ι → ι → ℂ) (x y : ι) :
    twoPhotonOut B (inputState Φ) (0, x) (1, y) =
      (Real.sqrt 2 : ℂ)⁻¹ * (B.e 0 0 * B.e 1 1 * Φ x y + B.e 0 1 * B.e 1 0 * Φ y x) := by
  simp [twoPhotonOut, inputState, Fin.sum_univ_two]; ring

omit [Fintype ι] in
lemma twoPhotonOut_inputState_10 (B : BeamSplitter) (Φ : ι → ι → ℂ) (x y : ι) :
    twoPhotonOut B (inputState Φ) (1, x) (0, y) =
      (Real.sqrt 2 : ℂ)⁻¹ * (B.e 0 0 * B.e 1 1 * Φ y x + B.e 0 1 * B.e 1 0 * Φ x y) := by
  simp [twoPhotonOut, inputState, Fin.sum_univ_two]; ring

/-- **HOM, general beam splitter.** `P_c = (T² + R²) ‖Φ‖² - 2 R T Re⟪Φ, SΦ⟫`. -/
theorem coincProb_out (B : BeamSplitter) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOut B (inputState Φ)) =
      (B.T ^ 2 + B.R ^ 2) * normSqAmp Φ - 2 * B.R * B.T * (swapInner Φ).re := by
  set a := B.e 0 0 * B.e 1 1
  set b := B.e 0 1 * B.e 1 0
  set g : ι → ι → ℝ := fun x y => normSq (a * Φ x y + b * Φ y x)
  have h1 : coincProb (twoPhotonOut B (inputState Φ)) =
      ∑ x, ∑ y, (g x y / 2 + g y x / 2) := by
    simp only [coincProb, twoPhotonOut_inputState_01, twoPhotonOut_inputState_10, map_mul,
      normSq_inv_sqrt_two, g, a, b]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [add_comm (B.e 0 0 * B.e 1 1 * Φ y x)]; ring
  have h2 : ∑ x, ∑ y, (g x y / 2 + g y x / 2) = ∑ x, ∑ y, g x y := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun x y => g y x)]; ring
  have hg : ∀ x y, g x y = B.T * B.T * normSq (Φ x y) + B.R * B.R * normSq (Φ y x) +
      2 * (conj a * b * (conj (Φ x y) * Φ y x)).re := by
    intro x y
    have hc : (a * Φ x y * conj (b * Φ y x)).re = (conj a * b * (conj (Φ x y) * Φ y x)).re := by
      rw [← Complex.conj_re]; congr 1; simp only [map_mul, Complex.conj_conj]; ring
    simp only [g]
    rw [Complex.normSq_add, hc, Complex.normSq_mul, Complex.normSq_mul]
    simp only [a, b, Complex.normSq_mul, BeamSplitter.normSq_e11, BeamSplitter.normSq_e01]
    simp only [BeamSplitter.T, BeamSplitter.R]
  have hcross : conj a * b = -((B.R * B.T : ℝ) : ℂ) := by
    simpa only [a, b, map_mul] using B.cross
  rw [h1, h2]
  simp only [hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x y => normSq (Φ y x)), hcross]
  have hre : ∑ x, ∑ y, (-((B.R * B.T : ℝ) : ℂ) * (conj (Φ x y) * Φ y x)).re =
      -(B.R * B.T) * (swapInner Φ).re := by
    simp only [swapInner, Complex.re_sum, Finset.mul_sum, ← Complex.ofReal_neg,
      Complex.re_ofReal_mul]
  rw [hre, normSqAmp]; ring

theorem coincProb_out_balanced (Φ : ι → ι → ℂ) (hΦ : normSqAmp Φ = 1) :
    coincProb (twoPhotonOut balanced (inputState Φ)) = (1 - (swapInner Φ).re) / 2 := by
  rw [coincProb_out, balanced_T, balanced_R, hΦ]; ring

/-- Product biphoton `Φ x y = φ₀ x φ₁ y`: `⟪Φ, SΦ⟫ = |⟪φ₀, φ₁⟫|²`. -/
theorem swapInner_product (φ₀ φ₁ : EuclideanSpace ℂ ι) :
    swapInner (fun x y => φ₀ x * φ₁ y) = ((‖inner ℂ φ₀ φ₁‖ ^ 2 : ℝ) : ℂ) := by
  have hi : inner ℂ φ₀ φ₁ = ∑ x, conj (φ₀ x) * φ₁ x := by
    simp [PiLp.inner_apply, mul_comm]
  have h : swapInner (fun x y => φ₀ x * φ₁ y) = inner ℂ φ₀ φ₁ * conj (inner ℂ φ₀ φ₁) := by
    rw [hi, map_sum, Finset.sum_mul_sum]
    simp only [swapInner, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normSqAmp_product (φ₀ φ₁ : EuclideanSpace ℂ ι) :
    normSqAmp (fun x y => φ₀ x * φ₁ y) = ‖φ₀‖ ^ 2 * ‖φ₁‖ ^ 2 := by
  simp only [normSqAmp, map_mul, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
    Complex.normSq_eq_norm_sq]

/-- **HOM dip.** Unit single-photon modes on a 50:50 splitter:
`P_c = (1 - |⟪φ₀, φ₁⟫|²) / 2`. -/
theorem coincProb_product_balanced (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
    (h₁ : ‖φ₁‖ = 1) :
    coincProb (twoPhotonOut balanced (inputState fun x y => φ₀ x * φ₁ y)) =
      (1 - ‖inner ℂ φ₀ φ₁‖ ^ 2) / 2 := by
  rw [coincProb_out_balanced _ (by rw [normSqAmp_product, h₀, h₁]; norm_num), swapInner_product,
    Complex.ofReal_re]

/-- Distinguishable reference: orthogonal modes give `P_c = 1/2`. -/
theorem coincProb_orthogonal_balanced (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
    (h₁ : ‖φ₁‖ = 1) (h : inner ℂ φ₀ φ₁ = 0) :
    coincProb (twoPhotonOut balanced (inputState fun x y => φ₀ x * φ₁ y)) = 1 / 2 := by
  rw [coincProb_product_balanced φ₀ φ₁ h₀ h₁, h]; norm_num

/-- **HOM visibility** `(P_dist - P_c) / P_dist = |⟪φ₀, φ₁⟫|² = |𝒪|²`. -/
theorem hom_visibility (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) :
    (1 / 2 - coincProb (twoPhotonOut balanced (inputState fun x y => φ₀ x * φ₁ y))) / (1 / 2) =
      ‖overlap φ₁ φ₀‖ ^ 2 := by
  rw [coincProb_product_balanced φ₀ φ₁ h₀ h₁, overlap, h₀, h₁]
  simp only [mul_one, Complex.ofReal_one, div_one]
  ring

end PhyslibQuantumOptics
