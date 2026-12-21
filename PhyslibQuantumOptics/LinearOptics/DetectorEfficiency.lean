/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.LinearOptics.GeneralTwoPort
import PhyslibQuantumOptics.LinearOptics.InducedCoherence

/-!
# Detector efficiency and spectral filtering

## Model (assumptions, all explicit)

* **Two-photon detection (HOM).** A photon reaching output port `p` in internal mode `x` is
  registered with probability `η (p, x) ∈ [0, 1]`, independently of the other photon: an ideal
  detector behind a loss channel that passes amplitude `√η` and sends `√(1 - η)` to an undetected
  mode. The probability that both photons are registered in `(a, b)` is `η a η b |Ψ a b|²`, i.e.
  the coincidence probability of the filtered amplitude `detFilter η Ψ`. A mode-dependent `η` is a
  spectral (or spatial, polarisation) filter.
* **Single-photon detection (ZWM).** A linear map `F` on the internal space (the amplitude filter,
  e.g. `√E` for a detector POVM element `E`) in front of the bucket detector; the count rate is
  `‖F (output)‖²`. Uniform efficiency `η` is `F = √η · id`.

## Results

* `normSq_detFilter`, `detected_add_undetected` : the filter gives `η a η b |Ψ a b|²`, and the
  four detected/lost branches add up to `|Ψ a b|²`.
* `coincProb_detFilter_le` : detection never adds coincidences (`η ≤ 1`).
* `coincProb_detFilter_port` : port-only efficiencies `η₀, η₁` scale coincidences by `η₀ η₁`.
* `coincProb_hom_efficiency`, `hom_visibility_efficiency` : HOM with detector efficiencies
  `η₀, η₁`: `P_c = η₀ η₁ ((T² + R²)‖Φ‖² - 2RT Re⟪Φ, SΦ⟫)`, and the visibility is unchanged.
* `detFilter_twoPhotonOutGen`, `detFilter_inputState` : a port-independent mode filter commutes
  with any mode-diagonal two-port and moves onto the biphoton, `Φ x y ↦ √η x √η y Φ x y`.
* `coincProb_hom_filtered`, `hom_visibility_filtered` : spectral filtering in HOM: with
  `ψₖ = √η · φₖ`, `P_c = (T² + R²)‖ψ₀‖²‖ψ₁‖² - 2RT |⟪ψ₀, ψ₁⟫|²`, visibility
  `2RT/(T² + R²) · |𝒪(ψ₀, ψ₁)|²`: the overlap of the *filtered* modes.
* `BeamSplitter.output_map`, `zwmState_map` : in ZWM the filter moves onto the pair states.
* `visibility_balanced_general` : 50:50, `|α| = |β|`, any norms: `V = 2|⟪φ₀, φ₁⟫| / (‖φ₀‖² + ‖φ₁‖²)`.
* `visibility_balanced_filtered` : with a filter `F`, `V = 2|⟪Fφ₀, Fφ₁⟫| / (‖Fφ₀‖² + ‖Fφ₁‖²)`.
* `visibility_efficiency` : uniform efficiency `η > 0` scales the fringe and leaves `V` unchanged.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate
open scoped ComplexInnerProductSpace

namespace PhyslibQuantumOptics

section TwoPhoton

variable {ι : Type*} [Fintype ι]

/-- Detected branch of a two-photon amplitude: each photon passes with amplitude `√η`. -/
noncomputable def detFilter (η : Fin 2 × ι → ℝ) (Ψ : TwoPhoton ι) : TwoPhoton ι :=
  fun a b => ((Real.sqrt (η a) * Real.sqrt (η b) : ℝ) : ℂ) * Ψ a b

omit [Fintype ι] in
theorem normSq_detFilter (η : Fin 2 × ι → ℝ) (hη : ∀ a, 0 ≤ η a) (Ψ : TwoPhoton ι)
    (a b : Fin 2 × ι) : normSq (detFilter η Ψ a b) = η a * η b * normSq (Ψ a b) := by
  rw [detFilter, Complex.normSq_mul, Complex.normSq_ofReal, mul_mul_mul_comm,
    Real.mul_self_sqrt (hη a), Real.mul_self_sqrt (hη b)]

omit [Fintype ι] in
/-- Completeness of the loss model: the four branches (both detected, one lost, both lost) carry
probabilities `η a η b`, `η a (1 - η b)`, `(1 - η a) η b`, `(1 - η a)(1 - η b)` that add to one. -/
theorem detected_add_undetected (η : Fin 2 × ι → ℝ) (hη : ∀ a, 0 ≤ η a) (Ψ : TwoPhoton ι)
    (a b : Fin 2 × ι) :
    normSq (detFilter η Ψ a b) + (η a * (1 - η b) + (1 - η a) * η b + (1 - η a) * (1 - η b)) *
      normSq (Ψ a b) = normSq (Ψ a b) := by
  rw [normSq_detFilter η hη]; ring

/-- Detection never adds coincidences. -/
theorem coincProb_detFilter_le (η : Fin 2 × ι → ℝ) (hη : ∀ a, 0 ≤ η a) (hη1 : ∀ a, η a ≤ 1)
    (Ψ : TwoPhoton ι) : coincProb (detFilter η Ψ) ≤ coincProb Ψ := by
  have h : ∀ a b, normSq (detFilter η Ψ a b) ≤ normSq (Ψ a b) := by
    intro a b
    rw [normSq_detFilter η hη]
    have : η a * η b ≤ 1 := mul_le_one₀ (hη1 a) (hη b) (hη1 b)
    nlinarith [Complex.normSq_nonneg (Ψ a b), mul_nonneg (hη a) (hη b)]
  unfold coincProb
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => add_le_add (h _ _) (h _ _)

/-- Port-only efficiencies `η₀`, `η₁`: coincidences scale by `η₀ η₁`. -/
theorem coincProb_detFilter_port (c : Fin 2 → ℝ) (hc : ∀ p, 0 ≤ c p) (Ψ : TwoPhoton ι) :
    coincProb (detFilter (fun a => c a.1) Ψ) = c 0 * c 1 * coincProb Ψ := by
  simp only [coincProb, normSq_detFilter (fun a => c a.1) (fun a => hc a.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **HOM with detector efficiencies** `η₀` (port `0`) and `η₁` (port `1`). -/
theorem coincProb_hom_efficiency (B : BeamSplitter) (Φ : ι → ι → ℂ) (η₀ η₁ : ℝ) (h₀ : 0 ≤ η₀)
    (h₁ : 0 ≤ η₁) :
    coincProb (detFilter (fun a => ![η₀, η₁] a.1) (twoPhotonOut B (inputState Φ))) =
      η₀ * η₁ * ((B.T ^ 2 + B.R ^ 2) * normSqAmp Φ - 2 * B.R * B.T * (swapInner Φ).re) := by
  rw [coincProb_detFilter_port ![η₀, η₁] (fun p => by fin_cases p <;> simpa), coincProb_out]
  rfl

/-- **Detector efficiency does not change the HOM visibility**: the reference rate of orthogonal
photons is scaled by the same `η₀ η₁`. -/
theorem hom_visibility_efficiency (B : BeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
    (h₁ : ‖φ₁‖ = 1) (η₀ η₁ : ℝ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) :
    (η₀ * η₁ * (B.T ^ 2 + B.R ^ 2) - coincProb (detFilter (fun a => ![η₀, η₁] a.1)
        (twoPhotonOut B (inputState fun x y => φ₀ x * φ₁ y)))) / (η₀ * η₁ * (B.T ^ 2 + B.R ^ 2)) =
      2 * B.R * B.T / (B.T ^ 2 + B.R ^ 2) * ‖inner ℂ φ₀ φ₁‖ ^ 2 := by
  rw [coincProb_hom_efficiency B _ η₀ η₁ hη₀.le hη₁.le, normSqAmp_product, h₀, h₁,
    swapInner_product, Complex.ofReal_re]
  have := B.T_sq_add_R_sq_pos
  field_simp
  ring

omit [Fintype ι] in
/-- A port-independent mode filter commutes with any mode-diagonal two-port. -/
theorem detFilter_twoPhotonOutGen (e : ι → ℝ) (M : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : TwoPhoton ι) :
    detFilter (fun a => e a.2) (twoPhotonOutGen M Ψ) =
      twoPhotonOutGen M (detFilter (fun a => e a.2) Ψ) := by
  funext a b
  simp only [detFilter, twoPhotonOutGen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  ring

omit [Fintype ι] in
/-- On the input, the filter acts on the biphoton: `Φ x y ↦ √η x √η y Φ x y`. -/
theorem detFilter_inputState (e : ι → ℝ) (Φ : ι → ι → ℂ) :
    detFilter (fun a => e a.2) (inputState Φ) =
      inputState (fun x y => ((Real.sqrt (e x) * Real.sqrt (e y) : ℝ) : ℂ) * Φ x y) := by
  funext a b
  simp only [detFilter, inputState]
  split_ifs <;> push_cast <;> ring

/-- **HOM with spectral filtering.** Identical filters `η(x)` in front of both detectors, product
input `φ₀ ⊗ φ₁`; write `ψₖ x = √η x · φₖ x` for the filtered modes. Then
`P_c = (T² + R²) ‖ψ₀‖² ‖ψ₁‖² - 2RT |⟪ψ₀, ψ₁⟫|²`. -/
theorem coincProb_hom_filtered (B : BeamSplitter) (e : ι → ℝ) (φ₀ φ₁ ψ₀ ψ₁ : EuclideanSpace ℂ ι)
    (hψ₀ : ∀ x, ψ₀ x = (Real.sqrt (e x) : ℂ) * φ₀ x)
    (hψ₁ : ∀ x, ψ₁ x = (Real.sqrt (e x) : ℂ) * φ₁ x) :
    coincProb (detFilter (fun a => e a.2) (twoPhotonOut B (inputState fun x y => φ₀ x * φ₁ y))) =
      (B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2) - 2 * B.R * B.T * ‖inner ℂ ψ₀ ψ₁‖ ^ 2 := by
  rw [← twoPhotonOutGen_const, detFilter_twoPhotonOutGen, detFilter_inputState,
    twoPhotonOutGen_const]
  have h : (fun x y => ((Real.sqrt (e x) * Real.sqrt (e y) : ℝ) : ℂ) * (φ₀ x * φ₁ y)) =
      fun x y => ψ₀ x * ψ₁ y := by
    funext x y; rw [hψ₀, hψ₁]; push_cast; ring
  rw [h, coincProb_out, normSqAmp_product, swapInner_product, Complex.ofReal_re]

/-- **Filtered HOM visibility** `= 2RT/(T² + R²) · |𝒪(ψ₀, ψ₁)|²`, the normalised overlap of the
filtered modes, relative to the filtered rate of orthogonal photons `(T² + R²)‖ψ₀‖²‖ψ₁‖²`. -/
theorem hom_visibility_filtered (B : BeamSplitter) (e : ι → ℝ) (φ₀ φ₁ ψ₀ ψ₁ : EuclideanSpace ℂ ι)
    (hψ₀ : ∀ x, ψ₀ x = (Real.sqrt (e x) : ℂ) * φ₀ x)
    (hψ₁ : ∀ x, ψ₁ x = (Real.sqrt (e x) : ℂ) * φ₁ x) (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) :
    ((B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2) - coincProb (detFilter (fun a => e a.2)
        (twoPhotonOut B (inputState fun x y => φ₀ x * φ₁ y)))) /
        ((B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2)) =
      2 * B.R * B.T / (B.T ^ 2 + B.R ^ 2) * ‖overlap ψ₀ ψ₁‖ ^ 2 := by
  rw [coincProb_hom_filtered B e φ₀ φ₁ ψ₀ ψ₁ hψ₀ hψ₁, overlap, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := B.T_sq_add_R_sq_pos
  have n₀ : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.2 h₀
  have n₁ : ‖ψ₁‖ ≠ 0 := norm_ne_zero_iff.2 h₁
  field_simp
  ring

end TwoPhoton

section ZWM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A linear filter in front of the detector moves onto the port amplitudes. -/
theorem BeamSplitter.output_map (B : BeamSplitter) (F : H →ₗ[ℂ] H) (ψ : Fin 2 → H) (q : Fin 2) :
    F (B.output ψ q) = B.output (fun p => F (ψ p)) q := by
  simp [BeamSplitter.output, map_sum, map_smul]

/-- ... and from there onto the pair states. -/
theorem zwmState_map (F : H →ₗ[ℂ] H) (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) :
    (fun p => F (zwmState α β φ₀ φ₁ θ p)) = zwmState α β (F φ₀) (F φ₁) θ := by
  funext p
  fin_cases p <;> simp [zwmState, map_smul]

/-- Filtered count rate in port `0`: `‖F(output)‖² = P(θ)` for the filtered pair states. -/
theorem detProb_filtered (B : BeamSplitter) (F : H →ₗ[ℂ] H) (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) :
    ‖F (B.output (zwmState α β φ₀ φ₁ θ) 0)‖ ^ 2 = B.detProb (zwmState α β (F φ₀) (F φ₁) θ) 0 := by
  rw [BeamSplitter.output_map, zwmState_map]; rfl

/-- **ZWM, 50:50, any norms.** `|α| = |β| ≠ 0`: `V = 2|⟪φ₀, φ₁⟫| / (‖φ₀‖² + ‖φ₁‖²)`. Unequal
intensities (`‖φ₀‖ ≠ ‖φ₁‖`) lower the visibility below `|𝒪|`. -/
theorem visibility_balanced_general (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β φ₀ φ₁ θ) 0) =
      2 * ‖⟪φ₀, φ₁⟫‖ / (‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2) := by
  rw [visibility_eq, zwmOffset, zwmAmp]
  have h1 : ‖balanced.e 0 0‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq]; exact balanced_T
  have h2 : ‖balanced.e 0 1‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, BeamSplitter.normSq_e01, balanced_R]
  have hprod : ‖balanced.e 0 0‖ * ‖balanced.e 0 1‖ = 1 / 2 := by
    have : (‖balanced.e 0 0‖ * ‖balanced.e 0 1‖) ^ 2 = (1 / 2) ^ 2 := by
      rw [mul_pow, h1, h2]; norm_num
    exact (pow_left_inj₀ (by positivity) (by norm_num) two_ne_zero).1 this
  have hα' : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
  simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, h1, h2, ← hαβ,
    Complex.norm_ofNat]
  rw [show 2 * (‖balanced.e 0 0‖ * ‖α‖ * (‖balanced.e 0 1‖ * ‖α‖) * ‖⟪φ₀, φ₁⟫‖) =
    2 * (‖balanced.e 0 0‖ * ‖balanced.e 0 1‖) * ‖α‖ ^ 2 * ‖⟪φ₀, φ₁⟫‖ by ring, hprod]
  rcases eq_or_ne (‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2) 0 with h | h
  · rw [show 1 / 2 * ‖α‖ ^ 2 * ‖φ₀‖ ^ 2 + 1 / 2 * ‖α‖ ^ 2 * ‖φ₁‖ ^ 2 =
      1 / 2 * ‖α‖ ^ 2 * (‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2) by ring, h]
    simp
  · field_simp
    ring

/-- **ZWM with a filter `F` in front of the detector** (50:50, `|α| = |β|`):
`V = 2|⟪Fφ₀, Fφ₁⟫| / (‖Fφ₀‖² + ‖Fφ₁‖²)`. -/
theorem visibility_balanced_filtered (F : H →ₗ[ℂ] H) (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖)
    (hα : α ≠ 0) :
    fringeVisibility (fun θ => ‖F (balanced.output (zwmState α β φ₀ φ₁ θ) 0)‖ ^ 2) =
      2 * ‖⟪F φ₀, F φ₁⟫‖ / (‖F φ₀‖ ^ 2 + ‖F φ₁‖ ^ 2) := by
  simp_rw [detProb_filtered]
  exact visibility_balanced_general α β (F φ₀) (F φ₁) hαβ hα

/-- **Uniform detector efficiency leaves the ZWM visibility unchanged.** -/
theorem visibility_efficiency (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) (η : ℝ) (hη : 0 < η) :
    fringeVisibility (fun θ => η * B.detProb (zwmState α β φ₀ φ₁ θ) 0) =
      fringeVisibility (fun θ => B.detProb (zwmState α β φ₀ φ₁ θ) 0) := by
  set c : ℂ := (Real.sqrt η : ℂ)
  have hc : ‖c‖ ^ 2 = η := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hη.le]
  have hfun : (fun θ => η * B.detProb (zwmState α β φ₀ φ₁ θ) 0) =
      fun θ => B.detProb (zwmState α β (c • φ₀) (c • φ₁) θ) 0 := by
    funext θ
    have := detProb_filtered B (c • LinearMap.id) α β φ₀ φ₁ θ
    simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul, mul_pow, hc] at this
    rw [← this]; rfl
  rw [hfun, visibility_eq, visibility_eq, zwmOffset, zwmOffset, zwmAmp, zwmAmp]
  simp only [norm_smul, mul_pow, hc, inner_smul_left, inner_smul_right, norm_mul,
    Complex.norm_conj, Complex.norm_ofNat]
  rw [show ‖c‖ = Real.sqrt η by rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]]
  have hs : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
  rcases eq_or_ne (normSq (B.e 0 0) * normSq α * ‖φ₀‖ ^ 2 + normSq (B.e 0 1) * normSq β * ‖φ₁‖ ^ 2)
    0 with h | h
  · rw [show normSq (B.e 0 0) * normSq α * (η * ‖φ₀‖ ^ 2) +
        normSq (B.e 0 1) * normSq β * (η * ‖φ₁‖ ^ 2) =
      η * (normSq (B.e 0 0) * normSq α * ‖φ₀‖ ^ 2 + normSq (B.e 0 1) * normSq β * ‖φ₁‖ ^ 2) by
        ring, h]
    simp
  · rw [show 2 * (‖conj (B.e 0 0 * α) * (B.e 0 1 * β)‖ *
          (Real.sqrt η * (Real.sqrt η * ‖⟪φ₀, φ₁⟫‖))) =
        η * (2 * (‖conj (B.e 0 0 * α) * (B.e 0 1 * β)‖ * ‖⟪φ₀, φ₁⟫‖)) by
        rw [← hs]; ring,
      show normSq (B.e 0 0) * normSq α * (η * ‖φ₀‖ ^ 2) +
        normSq (B.e 0 1) * normSq β * (η * ‖φ₁‖ ^ 2) =
      η * (normSq (B.e 0 0) * normSq α * ‖φ₀‖ ^ 2 + normSq (B.e 0 1) * normSq β * ‖φ₁‖ ^ 2) by
        ring]
    rw [mul_div_mul_left _ _ hη.ne']
    simp only [norm_mul]

end ZWM

end PhyslibQuantumOptics
