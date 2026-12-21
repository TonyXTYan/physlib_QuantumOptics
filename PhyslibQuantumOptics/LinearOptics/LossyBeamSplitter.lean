/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.LinearOptics.GeneralTwoPort

/-!
# Lossy beam splitters and Hong–Ou–Mandel

## Model (assumptions, all explicit)

* A **lossy beam splitter** is a `2 × 2` port matrix `M` that is a contraction:
  `∑_q |(M v)_q|² ≤ ∑_p |v_p|²` for every single-photon port amplitude `v`. The missing
  probability is absorption or scattering into modes that are not detected. It acts the same way
  on every internal mode (no dispersion; see `DispersiveBeamSplitter.lean`).
* Two photons, one per input port, joint internal amplitude `Φ`, bucket coincidence detection, as
  in `HongOuMandel.lean`; the output `twoPhotonOutGen` is the amplitude of both photons surviving.

## Results

* `BeamSplitter.isContraction` : a lossless splitter is a contraction (with equality,
  `BeamSplitter.normSq_mulVec`).
* `totalProb_twoPhotonOutGen_le` : both photons survive with probability at most the input one;
  `lossProb_nonneg` : the two-photon loss probability is nonnegative.
* `coincProb_lossy` : `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`,
  `a = M₀₀ M₁₁`, `b = M₀₁ M₁₀`.
* `coincProb_lossy_product`, `hom_visibility_lossy` : product unit modes,
  `P_c = |a|² + |b|² + 2 Re(conj a b) |⟪φ₀, φ₁⟫|²`, visibility
  `V = -2 Re(conj a b) / (|a|² + |b|²) · |⟪φ₀, φ₁⟫|²`; `abs_hom_visibility_lossy_le` : `|V| ≤ |⟪φ₀, φ₁⟫|²`.
* `BeamSplitter.re_conj_trans_refl` : lossless ⟹ `Re(conj a b) = -RT ≤ 0`, so a lossless splitter
  only gives a dip. With loss the sign is free:
* `symmetric`, `isContraction_symmetric_iff` : `[[t, r], [r, t]]` is a lossy splitter iff
  `|t + r| ≤ 1` and `|t - r| ≤ 1` (Barnett et al. 1998: `|t|² + |r|² ± 2 Re(t conj r) ≤ 1`).
* `coincProb_symmetric_identical` : identical photons, `P_c = |t² + r²|² ‖Φ‖²`.
* `hom_peak` : `t = r = 1/2` (the symmetric mode passes, the antisymmetric mode is absorbed):
  identical photons give *twice* the coincidences of orthogonal ones, a HOM peak.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate Matrix

namespace PhyslibQuantumOptics

/-- A `2 × 2` port matrix is a contraction: it never increases single-photon probability. -/
def IsContraction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, ∑ q, normSq ((M *ᵥ v) q) ≤ ∑ p, normSq (v p)

/-- A lossy two-port beam splitter (no dispersion). -/
structure LossyBeamSplitter where
  /-- The port matrix. -/
  M : Matrix (Fin 2) (Fin 2) ℂ
  /-- It is a contraction. -/
  contraction : IsContraction M

private lemma normSq_add'' (u v : ℂ) :
    normSq (u + v) = normSq u + normSq v + 2 * (conj u * v).re := by
  rw [Complex.normSq_add]
  have : (u * conj v).re = (conj u * v).re := by
    rw [← Complex.conj_re]; simp [mul_comm]
  rw [this]

/-- A lossless splitter preserves single-photon probability. -/
theorem BeamSplitter.normSq_mulVec (B : BeamSplitter) (v : Fin 2 → ℂ) :
    ∑ q, normSq (((B.U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) q) = ∑ p, normSq (v p) := by
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  change normSq (B.e 0 0 * v 0 + B.e 0 1 * v 1) + normSq (B.e 1 0 * v 0 + B.e 1 1 * v 1) = _
  rw [normSq_add'', normSq_add'', Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_mul]
  have h0 := B.normSq_col0
  have h1 : Complex.normSq (B.e 0 1) + Complex.normSq (B.e 1 1) = 1 := by
    rw [B.normSq_e01, B.normSq_e11]; exact B.R_add_T
  have hx : (conj (B.e 0 0 * v 0) * (B.e 0 1 * v 1)).re +
      (conj (B.e 1 0 * v 0) * (B.e 1 1 * v 1)).re = 0 := by
    rw [← Complex.add_re]
    have : conj (B.e 0 0 * v 0) * (B.e 0 1 * v 1) + conj (B.e 1 0 * v 0) * (B.e 1 1 * v 1) =
        (conj (B.e 0 0) * B.e 0 1 + conj (B.e 1 0) * B.e 1 1) * (conj (v 0) * v 1) := by
      simp only [map_mul]; ring
    rw [this, B.col_orth, zero_mul, Complex.zero_re]
  linear_combination (normSq (v 0)) * h0 + (normSq (v 1)) * h1 + 2 * hx

theorem BeamSplitter.isContraction (B : BeamSplitter) :
    IsContraction (B.U : Matrix (Fin 2) (Fin 2) ℂ) := fun v => (B.normSq_mulVec v).le

/-- A lossless beam splitter as a (trivially) lossy one. -/
def BeamSplitter.toLossy (B : BeamSplitter) : LossyBeamSplitter := ⟨B.U, B.isContraction⟩

variable {ι : Type*} [Fintype ι]

/-- Two applications of the contraction (one per photon): for a fixed pair of internal modes,
the surviving two-photon probability is at most the input one. -/
private lemma sum_normSq_two_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsContraction M)
    (v : Fin 2 → Fin 2 → ℂ) :
    ∑ p, ∑ q, normSq (∑ p₁, ∑ p₂, M p p₁ * M q p₂ * v p₁ p₂) ≤ ∑ p₁, ∑ p₂, normSq (v p₁ p₂) := by
  set W : Fin 2 → Fin 2 → ℂ := fun p₁ q => (M *ᵥ fun p₂ => v p₁ p₂) q
  have hout : ∀ p q, ∑ p₁, ∑ p₂, M p p₁ * M q p₂ * v p₁ p₂ = (M *ᵥ fun p₁ => W p₁ q) p := by
    intro p q
    simp only [W, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    ring
  simp_rw [hout]
  rw [Finset.sum_comm]
  calc ∑ q, ∑ p, normSq ((M *ᵥ fun p₁ => W p₁ q) p) ≤ ∑ q, ∑ p₁, normSq (W p₁ q) :=
        Finset.sum_le_sum fun q _ => hM _
    _ = ∑ p₁, ∑ q, normSq ((M *ᵥ fun p₂ => v p₁ p₂) q) := Finset.sum_comm
    _ ≤ ∑ p₁, ∑ p₂, normSq (v p₁ p₂) := Finset.sum_le_sum fun p₁ _ => hM _

private lemma sum_reorder' {M : Type*} [AddCommMonoid M] (f : Fin 2 → ι → Fin 2 → ι → M) :
    ∑ p, ∑ x, ∑ q, ∑ y, f p x q y = ∑ x, ∑ y, ∑ p, ∑ q, f p x q y := by
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]

/-- **Loss never creates probability.** Through a lossy splitter (on both photons), the
probability that both photons survive is at most the input probability. -/
theorem totalProb_twoPhotonOutGen_le (L : LossyBeamSplitter) (Ψ : TwoPhoton ι) :
    totalProb (twoPhotonOutGen (fun _ => L.M) Ψ) ≤ totalProb Ψ := by
  simp only [totalProb, Fintype.sum_prod_type]
  rw [sum_reorder', sum_reorder']
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  exact sum_normSq_two_le L.contraction fun p₁ p₂ => Ψ (p₁, x) (p₂, y)

/-- Probability that at least one photon is lost. -/
noncomputable def lossProb (L : LossyBeamSplitter) (Ψ : TwoPhoton ι) : ℝ :=
  totalProb Ψ - totalProb (twoPhotonOutGen (fun _ => L.M) Ψ)

theorem lossProb_nonneg (L : LossyBeamSplitter) (Ψ : TwoPhoton ι) : 0 ≤ lossProb L Ψ :=
  sub_nonneg.2 (totalProb_twoPhotonOutGen_le L Ψ)

/-- Both-transmitted amplitude `a = M₀₀ M₁₁` of a lossy splitter. -/
def LossyBeamSplitter.a (L : LossyBeamSplitter) : ℂ := L.M 0 0 * L.M 1 1

/-- Both-reflected amplitude `b = M₀₁ M₁₀` of a lossy splitter. -/
def LossyBeamSplitter.b (L : LossyBeamSplitter) : ℂ := L.M 0 1 * L.M 1 0

/-- **HOM through a lossy splitter.** `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`. -/
theorem coincProb_lossy (L : LossyBeamSplitter) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen (fun _ => L.M) (inputState Φ)) =
      (normSq L.a + normSq L.b) * normSqAmp Φ + 2 * (conj L.a * L.b).re * (swapInner Φ).re :=
  coincProb_outGen_const L.M Φ

/-- Product unit modes: `P_c = |a|² + |b|² + 2 Re(conj a b) |⟪φ₀, φ₁⟫|²`. -/
theorem coincProb_lossy_product (L : LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι)
    (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) :
    coincProb (twoPhotonOutGen (fun _ => L.M) (inputState fun x y => φ₀ x * φ₁ y)) =
      (normSq L.a + normSq L.b) + 2 * (conj L.a * L.b).re * ‖inner ℂ φ₀ φ₁‖ ^ 2 := by
  rw [coincProb_lossy, normSqAmp_product, h₀, h₁, swapInner_product, Complex.ofReal_re]; ring

/-- `2 |Re(conj a b)| ≤ |a|² + |b|²`. -/
lemma two_abs_re_conj_mul_le (a b : ℂ) : 2 * |(conj a * b).re| ≤ normSq a + normSq b := by
  have h := abs_re_le_norm (conj a * b)
  rw [norm_mul, Complex.norm_conj] at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- **HOM visibility of a lossy splitter**, relative to orthogonal photons (`P_dist = |a|² + |b|²`):
`V = -2 Re(conj a b) / (|a|² + |b|²) · |⟪φ₀, φ₁⟫|²`. Positive `V` is a dip, negative a peak. -/
theorem hom_visibility_lossy (L : LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι)
    (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) (hP : normSq L.a + normSq L.b ≠ 0) :
    ((normSq L.a + normSq L.b) -
        coincProb (twoPhotonOutGen (fun _ => L.M) (inputState fun x y => φ₀ x * φ₁ y))) /
      (normSq L.a + normSq L.b) =
      -2 * (conj L.a * L.b).re / (normSq L.a + normSq L.b) * ‖inner ℂ φ₀ φ₁‖ ^ 2 := by
  rw [coincProb_lossy_product L φ₀ φ₁ h₀ h₁]
  field_simp
  ring

/-- `|V| ≤ |⟪φ₀, φ₁⟫|²` for any lossy splitter. -/
theorem abs_hom_visibility_lossy_le (L : LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι)
    (hP : 0 < normSq L.a + normSq L.b) :
    |-2 * (conj L.a * L.b).re / (normSq L.a + normSq L.b) * ‖inner ℂ φ₀ φ₁‖ ^ 2| ≤
      ‖inner ℂ φ₀ φ₁‖ ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos hP, abs_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [div_le_one hP, abs_neg, abs_two]
  exact two_abs_re_conj_mul_le _ _

/-- Lossless splitter: `Re(conj a b) = -RT ≤ 0`, so only a dip is possible. -/
theorem BeamSplitter.re_conj_trans_refl (B : BeamSplitter) :
    (conj (B.toLossy.a) * B.toLossy.b).re = -(B.R * B.T) := by
  have h := B.cross
  simp only [LossyBeamSplitter.a, LossyBeamSplitter.b, BeamSplitter.toLossy]
  change (conj (B.e 0 0 * B.e 1 1) * (B.e 0 1 * B.e 1 0)).re = _
  rw [h, Complex.neg_re, Complex.ofReal_re]

/-! ### Symmetric lossy splitter -/

/-- The symmetric port matrix `[[t, r], [r, t]]`. -/
def symmetricMatrix (t r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, r; r, t]

/-- `|t v₀ + r v₁|² + |r v₀ + t v₁|² = (|t + r|²|v₀ + v₁|² + |t - r|²|v₀ - v₁|²) / 2`: the
symmetric and antisymmetric port modes are eigenmodes with eigenvalues `t ± r`. -/
private lemma symmetric_normSq (t r v₀ v₁ : ℂ) :
    normSq (t * v₀ + r * v₁) + normSq (r * v₀ + t * v₁) =
      (normSq (t + r) * normSq (v₀ + v₁) + normSq (t - r) * normSq (v₀ - v₁)) / 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma normSq_parallelogram (v₀ v₁ : ℂ) :
    normSq (v₀ + v₁) + normSq (v₀ - v₁) = 2 * (normSq v₀ + normSq v₁) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **Barnett's condition.** `[[t, r], [r, t]]` is a lossy beam splitter iff
`|t + r| ≤ 1` and `|t - r| ≤ 1`. -/
theorem isContraction_symmetric_iff (t r : ℂ) :
    IsContraction (symmetricMatrix t r) ↔ ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1 := by
  have hmv : ∀ v : Fin 2 → ℂ, ∑ q, normSq ((symmetricMatrix t r *ᵥ v) q) =
      normSq (t * v 0 + r * v 1) + normSq (r * v 0 + t * v 1) := by
    intro v
    simp [symmetricMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    have h1 := h ![1, 1]
    have h2 := h ![1, -1]
    rw [hmv, symmetric_normSq] at h1 h2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    norm_num [Complex.normSq_apply] at h1 h2
    have e1 : normSq (t + r) ≤ 1 := by
      have : normSq ((1 : ℂ) + 1) = 4 := by norm_num [Complex.normSq_apply]
      simp only [Complex.normSq_apply] at this ⊢
      nlinarith [h1]
    have e2 : normSq (t - r) ≤ 1 := by
      simp only [Complex.normSq_apply] at ⊢
      nlinarith [h2]
    rw [Complex.normSq_eq_norm_sq] at e1 e2
    exact ⟨by nlinarith [norm_nonneg (t + r)], by nlinarith [norm_nonneg (t - r)]⟩
  · rintro ⟨h1, h2⟩ v
    rw [hmv, symmetric_normSq, Fin.sum_univ_two]
    have e1 : normSq (t + r) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (t + r)]
    have e2 : normSq (t - r) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (t - r)]
    have hp := normSq_parallelogram (v 0) (v 1)
    have n1 := Complex.normSq_nonneg (v 0 + v 1)
    have n2 := Complex.normSq_nonneg (v 0 - v 1)
    nlinarith [mul_le_mul_of_nonneg_right e1 n1, mul_le_mul_of_nonneg_right e2 n2]

/-- The symmetric lossy splitter, given Barnett's condition. -/
def symmetric (t r : ℂ) (h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1) : LossyBeamSplitter :=
  ⟨symmetricMatrix t r, (isContraction_symmetric_iff t r).2 h⟩

/-- Identical photons (`Φ y x = Φ x y`) through a symmetric splitter:
`P_c = |t² + r²|² ‖Φ‖²` (the two paths add with amplitude `t² + r²`). -/
theorem coincProb_symmetric_identical (t r : ℂ) (h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1)
    (Φ : ι → ι → ℂ) (hΦ : ∀ x y, Φ y x = Φ x y) :
    coincProb (twoPhotonOutGen (fun _ => (symmetric t r h).M) (inputState Φ)) =
      normSq (t ^ 2 + r ^ 2) * normSqAmp Φ := by
  rw [coincProb_outGen]
  simp only [hΦ, transAmp, reflAmp, symmetric, symmetricMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  rw [normSqAmp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_mul, Complex.normSq_mul]; ring_nf

/-- The splitter `t = r = 1/2`: the symmetric port mode passes, the antisymmetric one is absorbed. -/
noncomputable def halfAbsorbing : LossyBeamSplitter :=
  symmetric (1 / 2) (1 / 2) (by norm_num)

/-- **HOM peak.** Through `halfAbsorbing`, identical unit photons give coincidence probability
`1/4`, twice the `1/8` of orthogonal photons: loss can turn the dip into a peak. -/
theorem hom_peak (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hφψ : inner ℂ φ ψ = 0) :
    coincProb (twoPhotonOutGen (fun _ => halfAbsorbing.M) (inputState fun x y => φ x * φ y)) =
      1 / 4 ∧
    coincProb (twoPhotonOutGen (fun _ => halfAbsorbing.M) (inputState fun x y => φ x * ψ y)) =
      1 / 8 := by
  have ha : halfAbsorbing.a = 1 / 4 := by
    simp [halfAbsorbing, symmetric, symmetricMatrix, LossyBeamSplitter.a]; norm_num
  have hb : halfAbsorbing.b = 1 / 4 := by
    simp [halfAbsorbing, symmetric, symmetricMatrix, LossyBeamSplitter.b]; norm_num
  have hn : ‖inner ℂ φ φ‖ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  refine ⟨?_, ?_⟩
  · rw [coincProb_lossy_product _ φ φ hφ hφ, ha, hb, hn]; norm_num [Complex.normSq_apply]
  · rw [coincProb_lossy_product _ φ ψ hφ hψ, ha, hb, hφψ]; norm_num [Complex.normSq_apply]

end PhyslibQuantumOptics
