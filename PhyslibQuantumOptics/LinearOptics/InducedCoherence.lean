/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.LinearOptics.BeamSplitter
import PhyslibQuantumOptics.ModeOverlap.Overlap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Zou–Wang–Mandel induced coherence: visibility = |𝒪|

## Model (assumptions, all explicit)

* **Low gain, one pair.** The two crystals emit one signal–idler pair in total, coherently:
  crystal `k` with amplitude `α`, resp. `e^{iθ} β`. The state is
  `|Ψ(θ)⟩ = α |path 0⟩ ⊗ φ₀ + e^{iθ} β |path 1⟩ ⊗ φ₁`, with `φₖ ∈ H` the full internal state of
  pair `k` (signal internal modes ⊗ idler, including any loss modes). `θ` is the scanned phase.
* **Lossless, mode-independent beam splitter** `B` on the signal path label (`BeamSplitter.lean`).
* **Bucket detector** in output port `0`: it registers the signal in any internal mode and the
  idler is not detected, so the count rate is `‖⟨0| B |Ψ⟩‖²` (partial trace over `H`).

## Results

* `detProb_eq` : `P(θ) = A + Re(e^{iθ} z)` with
  `A = |B₀₀|²|α|²‖φ₀‖² + |B₀₁|²|β|²‖φ₁‖²`, `z = 2 conj(B₀₀ α) B₀₁ β ⟪φ₀, φ₁⟫`.
* `isGreatest_detProb`, `isLeast_detProb` : the fringe extremes are `A ± |z|`.
* `visibility_eq` : `V = |z| / A`.
* `visibility_balanced` : 50:50 splitter, `|α| = |β|`, unit `φₖ` ⟹ `V = |⟪φ₀, φ₁⟫| = |𝒪|`.
* `inner_of_transmission` / `visibility_balanced_transmission` : if crystal 1's idler crosses an
  object of amplitude transmission `τ` before crystal 2 (`φ₀ = τ χ + λ`, `λ ⟂ φ₁`), then
  `V = |τ| |⟪χ, φ₁⟫|`.
  `norm_transmission_le_one` / `visibility_balanced_transmission_le` : with `χ` unit and `λ ⟂ χ`,
  `|τ| ≤ 1`, so an object can only lower `V`.
* `inner_tmul_tmul` : for product states `φₖ = sₖ ⊗ iₖ`, `⟪φ₀, φ₁⟫ = ⟪s₀, s₁⟫ ⟪i₀, i₁⟫`.
* `visibility_balanced_product` : identical unit signals, unit idlers ⟹ `V = |⟪i₀, i₁⟫|`.

Only output port `0` is treated; port `1` is the same computation with the second row of `B`.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate
open scoped ComplexInnerProductSpace

namespace PhyslibQuantumOptics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Output amplitude in port `q` of a single photon with path amplitudes `ψ`. -/
def BeamSplitter.output (B : BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : H :=
  ∑ p, B.e q p • ψ p

/-- Bucket-detector probability in port `q` (internal modes, incl. the idler, traced out). -/
noncomputable def BeamSplitter.detProb (B : BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : ℝ :=
  ‖B.output ψ q‖ ^ 2

/-- Two-crystal state: path `0` carries `α φ₀`, path `1` carries `e^{iθ} β φ₁`. -/
noncomputable def zwmState (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) : Fin 2 → H :=
  ![α • φ₀, (exp (θ * I) * β) • φ₁]

/-- Fringe offset `A`. -/
noncomputable def zwmOffset (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℝ :=
  normSq (B.e 0 0) * normSq α * ‖φ₀‖ ^ 2 + normSq (B.e 0 1) * normSq β * ‖φ₁‖ ^ 2

/-- Complex fringe amplitude `z`. -/
noncomputable def zwmAmp (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℂ :=
  2 * (conj (B.e 0 0 * α) * (B.e 0 1 * β) * ⟪φ₀, φ₁⟫)

variable (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H)

/-- **Fringe.** `P(θ) = A + Re(e^{iθ} z)`. -/
theorem detProb_eq (θ : ℝ) :
    B.detProb (zwmState α β φ₀ φ₁ θ) 0 =
      zwmOffset B α β φ₀ φ₁ + (exp (θ * I) * zwmAmp B α β φ₀ φ₁).re := by
  simp only [BeamSplitter.detProb, BeamSplitter.output, zwmState, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, norm_smul, norm_smul, zwmOffset, zwmAmp]
  have hre : (exp (θ * I) * (2 * (conj (B.e 0 0 * α) * (B.e 0 1 * β) * ⟪φ₀, φ₁⟫))).re =
      2 * (conj (B.e 0 0 * α) * (B.e 0 1 * (exp (θ * I) * β)) * ⟪φ₀, φ₁⟫).re := by
    rw [show exp (θ * I) * (2 * (conj (B.e 0 0 * α) * (B.e 0 1 * β) * ⟪φ₀, φ₁⟫)) =
      (2 : ℝ) * (conj (B.e 0 0 * α) * (B.e 0 1 * (exp (θ * I) * β)) * ⟪φ₀, φ₁⟫) by push_cast; ring,
      re_ofReal_mul]
  rw [hre]
  simp only [Complex.normSq_eq_norm_sq, norm_mul, norm_exp_ofReal_mul_I, one_mul,
    RCLike.re_to_complex]
  ring_nf

/-- `Re(e^{iθ} z)` ranges exactly over `[-|z|, |z|]`. -/
lemma isGreatest_re_exp_mul (z : ℂ) :
    IsGreatest (Set.range fun θ : ℝ => (exp (θ * I) * z).re) ‖z‖ := by
  refine ⟨⟨-arg z, ?_⟩, ?_⟩
  · have h : exp (↑(-arg z) * I) * z = ‖z‖ := by
      calc exp (↑(-arg z) * I) * z = exp (↑(-arg z) * I) * (‖z‖ * exp (arg z * I)) := by
            rw [norm_mul_exp_arg_mul_I]
        _ = ‖z‖ := by
            rw [mul_left_comm, ← exp_add]; push_cast
            rw [show -(↑(arg z) : ℂ) * I + ↑(arg z) * I = 0 by ring, exp_zero, mul_one]
    simp only [h, ofReal_re]
  · rintro _ ⟨θ, rfl⟩
    calc (exp (θ * I) * z).re ≤ ‖exp (θ * I) * z‖ := re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

lemma isLeast_re_exp_mul (z : ℂ) :
    IsLeast (Set.range fun θ : ℝ => (exp (θ * I) * z).re) (-‖z‖) := by
  refine ⟨⟨Real.pi - arg z, ?_⟩, ?_⟩
  · have h : exp (↑(Real.pi - arg z) * I) * z = -‖z‖ := by
      calc exp (↑(Real.pi - arg z) * I) * z =
            exp (↑(Real.pi - arg z) * I) * (‖z‖ * exp (arg z * I)) := by
            rw [norm_mul_exp_arg_mul_I]
        _ = -‖z‖ := by
            rw [mul_left_comm, ← exp_add]; push_cast
            rw [show (↑Real.pi - ↑(arg z)) * I + ↑(arg z) * I = ↑Real.pi * I by ring,
              exp_pi_mul_I]
            ring
    simp only [h, neg_re, ofReal_re]
  · rintro _ ⟨θ, rfl⟩
    have := neg_le_of_abs_le (abs_re_le_norm (exp (θ * I) * z))
    rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul] at this

/-- Fringe maximum `A + |z|`. -/
theorem isGreatest_detProb :
    IsGreatest (Set.range fun θ => B.detProb (zwmState α β φ₀ φ₁ θ) 0)
      (zwmOffset B α β φ₀ φ₁ + ‖zwmAmp B α β φ₀ φ₁‖) := by
  simp_rw [detProb_eq]
  have h := isGreatest_re_exp_mul (zwmAmp B α β φ₀ φ₁)
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := h.1; exact ⟨θ, by simp only at hθ ⊢; rw [hθ]⟩
  · rintro _ ⟨θ, rfl⟩; have := h.2 ⟨θ, rfl⟩; simp only at this ⊢; linarith

/-- Fringe minimum `A - |z|`. -/
theorem isLeast_detProb :
    IsLeast (Set.range fun θ => B.detProb (zwmState α β φ₀ φ₁ θ) 0)
      (zwmOffset B α β φ₀ φ₁ - ‖zwmAmp B α β φ₀ φ₁‖) := by
  simp_rw [detProb_eq]
  have h := isLeast_re_exp_mul (zwmAmp B α β φ₀ φ₁)
  refine ⟨?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := h.1; exact ⟨θ, by simp only at hθ ⊢; rw [hθ]; ring⟩
  · rintro _ ⟨θ, rfl⟩; have := h.2 ⟨θ, rfl⟩; simp only at this ⊢; linarith

/-- Fringe visibility `(P_max - P_min) / (P_max + P_min)` of a phase scan. -/
noncomputable def fringeVisibility (P : ℝ → ℝ) : ℝ :=
  (sSup (Set.range P) - sInf (Set.range P)) / (sSup (Set.range P) + sInf (Set.range P))

/-- **Visibility** `V = |z| / A`.

If `A = 0` (no light reaches port `0`) then `|z| ≤ A` forces `z = 0`, and both sides are `0`
only by Lean's convention `x / 0 = 0`; the physical statement assumes `A > 0`, which holds e.g.
under the hypotheses of `visibility_balanced` (there `A = |α|²`). -/
theorem visibility_eq :
    fringeVisibility (fun θ => B.detProb (zwmState α β φ₀ φ₁ θ) 0) =
      ‖zwmAmp B α β φ₀ φ₁‖ / zwmOffset B α β φ₀ φ₁ := by
  rw [fringeVisibility, (isGreatest_detProb B α β φ₀ φ₁).csSup_eq,
    (isLeast_detProb B α β φ₀ φ₁).csInf_eq]
  ring_nf

/-- **Zou–Wang–Mandel.** 50:50 splitter, equal pair amplitudes, normalised pair states:
the signal fringe visibility is `|⟪φ₀, φ₁⟫| = |𝒪|`. -/
theorem visibility_balanced (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β φ₀ φ₁ θ) 0) = ‖⟪φ₀, φ₁⟫‖ := by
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
  simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, h₀, h₁, h1, h2, ← hαβ,
    Complex.norm_ofNat]
  rw [show 2 * (‖balanced.e 0 0‖ * ‖α‖ * (‖balanced.e 0 1‖ * ‖α‖) * ‖⟪φ₀, φ₁⟫‖) =
    2 * (‖balanced.e 0 0‖ * ‖balanced.e 0 1‖) * ‖α‖ ^ 2 * ‖⟪φ₀, φ₁⟫‖ by ring, hprod]
  field_simp
  ring

/-- Same, stated with the normalised overlap `𝒪` of `Overlap.lean`. -/
theorem visibility_balanced_overlap (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (h₀ : ‖φ₀‖ = 1)
    (h₁ : ‖φ₁‖ = 1) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β φ₀ φ₁ θ) 0) =
      ‖overlap φ₀ φ₁‖ := by
  rw [visibility_balanced α β φ₀ φ₁ hαβ hα h₀ h₁, overlap, h₀, h₁]; simp

/-- Idler transmission `τ` between the crystals: if `φ₀ = τ χ + λ` with the loss part `λ`
orthogonal to `φ₁`, then `⟪φ₀, φ₁⟫ = conj τ ⟪χ, φ₁⟫`. -/
theorem inner_of_transmission (τ : ℂ) (χ l : H) (hl : ⟪l, φ₁⟫ = 0) :
    ⟪τ • χ + l, φ₁⟫ = conj τ * ⟪χ, φ₁⟫ := by
  rw [inner_add_left, inner_smul_left, hl, add_zero]

/-- **ZWM with an object.** `V = |τ| |⟪χ, φ₁⟫|`.

As stated this is algebra: `χ` and `l` are only constrained by `‖τ χ + l‖ = 1` and `l ⟂ φ₁`.
For `τ` to be the object's amplitude transmission, take `χ` a unit vector and `l ⟂ χ` (the
reflected/absorbed part); then `|τ| ≤ 1` (`norm_transmission_le_one`) and
`V ≤ |⟪χ, φ₁⟫|` (`visibility_balanced_transmission_le`). -/
theorem visibility_balanced_transmission (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (τ : ℂ) (χ l : H)
    (hl : ⟪l, φ₁⟫ = 0) (h₀ : ‖τ • χ + l‖ = 1) (h₁ : ‖φ₁‖ = 1) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β (τ • χ + l) φ₁ θ) 0) =
      ‖τ‖ * ‖⟪χ, φ₁⟫‖ := by
  rw [visibility_balanced α β _ φ₁ hαβ hα h₀ h₁, inner_of_transmission φ₁ τ χ l hl, norm_mul,
    Complex.norm_conj]

/-- With `χ` a unit vector and the loss part `l ⟂ χ`, normalisation of `τ χ + l` forces
`|τ|² + ‖l‖² = 1`, so `|τ| ≤ 1`: `τ` is a genuine amplitude transmission. -/
theorem norm_transmission_le_one (τ : ℂ) (χ l : H) (hχ : ‖χ‖ = 1) (hχl : ⟪χ, l⟫ = 0)
    (h₀ : ‖τ • χ + l‖ = 1) : ‖τ‖ ≤ 1 := by
  have h : ‖τ • χ + l‖ ^ 2 = 1 := by rw [h₀, one_pow]
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hχl, mul_zero, map_zero, norm_smul, hχ,
    mul_one] at h
  nlinarith [norm_nonneg l, norm_nonneg τ]

/-- **An object can only lower the ZWM visibility**: `V = |τ| |⟪χ, φ₁⟫| ≤ |⟪χ, φ₁⟫|`, with
equality iff `|τ| = 1` or `⟪χ, φ₁⟫ = 0`. -/
theorem visibility_balanced_transmission_le (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (τ : ℂ) (χ l : H)
    (hχ : ‖χ‖ = 1) (hχl : ⟪χ, l⟫ = 0) (hl : ⟪l, φ₁⟫ = 0) (h₀ : ‖τ • χ + l‖ = 1)
    (h₁ : ‖φ₁‖ = 1) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β (τ • χ + l) φ₁ θ) 0) ≤
      ‖⟪χ, φ₁⟫‖ := by
  rw [visibility_balanced_transmission α β φ₁ hαβ hα τ χ l hl h₀ h₁]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_transmission_le_one τ χ l hχ hχl h₀)

/-- Product pair states: the overlap factorises into signal and idler overlaps. -/
theorem inner_tmul_tmul {S I : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] (s₀ s₁ : S) (i₀ i₁ : I) :
    ⟪s₀ ⊗ₜ[ℂ] i₀, s₁ ⊗ₜ[ℂ] i₁⟫ = ⟪s₀, s₁⟫ * ⟪i₀, i₁⟫ :=
  TensorProduct.inner_tmul ℂ s₀ s₁ i₀ i₁

/-- **ZWM for product pair states.** If both crystals emit the same unit signal state `s` and
idler states `i₀`, `i₁` (`φₖ = s ⊗ iₖ`), the signal fringe visibility is the idler overlap
`|⟪i₀, i₁⟫|`: the signal fringes measure the idler distinguishability. -/
theorem visibility_balanced_product {S I : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0)
    (s : S) (i₀ i₁ : I) (hs : ‖s‖ = 1) (h₀ : ‖i₀‖ = 1) (h₁ : ‖i₁‖ = 1) :
    fringeVisibility (fun θ => balanced.detProb (zwmState α β (s ⊗ₜ[ℂ] i₀) (s ⊗ₜ[ℂ] i₁) θ) 0) =
      ‖⟪i₀, i₁⟫‖ := by
  rw [visibility_balanced α β _ _ hαβ hα (by rw [TensorProduct.norm_tmul, hs, h₀, mul_one])
    (by rw [TensorProduct.norm_tmul, hs, h₁, mul_one]), inner_tmul_tmul,
    inner_self_eq_norm_sq_to_K, hs]
  simp

end PhyslibQuantumOptics
