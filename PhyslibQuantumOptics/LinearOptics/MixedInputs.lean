/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.LinearOptics.HongOuMandel
import PhyslibQuantumOptics.LinearOptics.InducedCoherence
import PhyslibQuantumOptics.QuantumInfo.SchmidtNumber
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Mixed-state inputs to Hong–Ou–Mandel and Zou–Wang–Mandel

## Model (assumptions, all explicit)

* **Mixed biphoton (HOM).** The joint internal state of the two photons (port-`0` photon first) is
  a density matrix `ρ` on `ι × ι`. A mixed state is realised by an ensemble of pure biphotons
  `Φ_k` with weights `w_k`; its density matrix is `ensembleDensity w Φ`, and the coincidence
  probability is the ensemble average of `coincProb_out`. `ensemble_coincProb` shows the average
  depends on the ensemble only through `ρ`, which justifies `mixedCoincProb B ρ` as *the*
  coincidence probability of `ρ`.
* **Independent photons.** Photon `0` in state `ρ₀`, photon `1` in `ρ₁` (Physlib `MState`s): the
  joint state is `ρ₀ ⊗ ρ₁` (Kronecker product).
* **Heralded photons.** A pure signal–idler state `ψ` whose idler is detected by a bucket detector
  (any mode, unit efficiency) leaves the signal in the reduced state `Tr_idler |ψ⟩⟨ψ|`.
* **ZWM ensemble.** The pair states `(φ₀, φ₁)` of the two crystals are drawn from an ensemble
  `(w_k, φ₀ k, φ₁ k)` (e.g. pump or path-length fluctuations), with common emission amplitudes.

## Results

* `trace_ensembleDensity`, `swapTrace_ensembleDensity` : `Tr ρ = ∑ w_k ‖Φ_k‖²`,
  `Tr(ρ S) = ∑ w_k ⟪Φ_k, SΦ_k⟫`.
* `ensemble_coincProb` : `∑ w_k P_c(Φ_k) = (T² + R²) Re Tr ρ - 2RT Re Tr(ρ S)`.
* `swapTrace_kronecker` : `Tr((ρ₀ ⊗ ρ₁) S) = Tr(ρ₀ ρ₁)`.
* `mixedCoincProb_product`, `mixedCoincProb_product_balanced` : independent photons,
  `P_c = (T² + R²) - 2RT Re Tr(ρ₀ρ₁)`; 50:50 ⟹ `(1 - Re Tr(ρ₀ρ₁))/2`.
* `hom_visibility_mixed` : visibility `Re Tr(ρ₀ ρ₁)`; `hom_visibility_identical` : identical
  photons, visibility = purity `Tr ρ²`.
* `hom_visibility_heralded` : two independent identical heralded sources: visibility `= 1 / K`,
  `K` the effective Schmidt number (`SchmidtNumber.lean`) of the pair state.
* `detProb_ensemble`, `visibility_ensemble` : the averaged ZWM fringe is again `A + Re(e^{iθ} z)`
  with `A = ∑ w_k A_k`, `z = ∑ w_k z_k`; visibility `|∑ w_k z_k| / ∑ w_k A_k`.
* `visibility_ensemble_balanced`, `visibility_ensemble_le` : 50:50, `|α| = |β|`, unit states:
  `V = |∑ w_k ⟪φ₀ k, φ₁ k⟫| ≤ ∑ w_k |⟪φ₀ k, φ₁ k⟫|`: averaging never raises the visibility.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate Matrix
open scoped Kronecker ComplexInnerProductSpace

namespace PhyslibQuantumOptics

section HOM

variable {ι : Type*} [Fintype ι]

/-- Density matrix of an ensemble of biphotons: `ρ = ∑ w_k |Φ_k⟩⟨Φ_k|`. -/
def ensembleDensity {κ : Type*} [Fintype κ] (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => ∑ k, (w k : ℂ) * (Φ k a.1 a.2 * conj (Φ k b.1 b.2))

/-- Exchange trace `Tr(ρ S) = ∑_{x,y} ρ (y, x) (x, y)`, `S` the swap of the two photons. -/
def swapTrace (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℂ := ∑ x, ∑ y, ρ (y, x) (x, y)

variable {κ : Type*} [Fintype κ]

theorem trace_ensembleDensity (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
    (ensembleDensity w Φ).trace = ∑ k, ((w k * normSqAmp (Φ k) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ensembleDensity, Fintype.sum_prod_type]
  rw [show (∑ x, ∑ y, ∑ k, (w k : ℂ) * (Φ k x y * conj (Φ k x y))) =
      ∑ k, ∑ x, ∑ y, (w k : ℂ) * (Φ k x y * conj (Φ k x y)) from
    (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [normSqAmp, Complex.ofReal_mul, Complex.ofReal_sum, Complex.mul_conj, Finset.mul_sum]

theorem swapTrace_ensembleDensity (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
    swapTrace (ensembleDensity w Φ) = ∑ k, (w k : ℂ) * swapInner (Φ k) := by
  simp only [swapTrace, ensembleDensity, swapInner]
  rw [show (∑ x, ∑ y, ∑ k, (w k : ℂ) * (Φ k y x * conj (Φ k x y))) =
      ∑ k, ∑ x, ∑ y, (w k : ℂ) * (Φ k y x * conj (Φ k x y)) from
    (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Coincidence probability of a mixed biphoton `ρ` (justified by `ensemble_coincProb`). -/
noncomputable def mixedCoincProb (B : BeamSplitter) (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ :=
  (B.T ^ 2 + B.R ^ 2) * ρ.trace.re - 2 * B.R * B.T * (swapTrace ρ).re

/-- **Mixed HOM.** The ensemble average of the coincidence probability depends only on the
density matrix: `∑ w_k P_c(Φ_k) = (T² + R²) Re Tr ρ - 2RT Re Tr(ρ S)`. -/
theorem ensemble_coincProb (B : BeamSplitter) (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
    ∑ k, w k * coincProb (twoPhotonOut B (inputState (Φ k))) =
      mixedCoincProb B (ensembleDensity w Φ) := by
  simp only [mixedCoincProb, trace_ensembleDensity, swapTrace_ensembleDensity, coincProb_out,
    Complex.re_sum, Complex.ofReal_re, Complex.re_ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Two ensembles with the same density matrix give the same coincidence rate. -/
theorem ensemble_coincProb_eq (B : BeamSplitter) {κ' : Type*} [Fintype κ'] (w : κ → ℝ)
    (Φ : κ → ι → ι → ℂ) (w' : κ' → ℝ) (Φ' : κ' → ι → ι → ℂ)
    (h : ensembleDensity w Φ = ensembleDensity w' Φ') :
    ∑ k, w k * coincProb (twoPhotonOut B (inputState (Φ k))) =
      ∑ k, w' k * coincProb (twoPhotonOut B (inputState (Φ' k))) := by
  rw [ensemble_coincProb, ensemble_coincProb, h]

/-- `Tr((ρ₀ ⊗ ρ₁) S) = Tr(ρ₀ ρ₁)`. -/
theorem swapTrace_kronecker (ρ₀ ρ₁ : Matrix ι ι ℂ) : swapTrace (ρ₀ ⊗ₖ ρ₁) = (ρ₀ * ρ₁).trace := by
  simp only [swapTrace, Matrix.kronecker_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

/-- **HOM with independent mixed photons**: `P_c = (T² + R²) - 2RT Re Tr(ρ₀ ρ₁)`. -/
theorem mixedCoincProb_product (B : BeamSplitter) (ρ₀ ρ₁ : MState ι) :
    mixedCoincProb B (ρ₀.m ⊗ₖ ρ₁.m) = (B.T ^ 2 + B.R ^ 2) - 2 * B.R * B.T * (ρ₀.m * ρ₁.m).trace.re := by
  rw [mixedCoincProb, Matrix.trace_kronecker, MState.tr', MState.tr', swapTrace_kronecker]
  simp

theorem mixedCoincProb_product_balanced (ρ₀ ρ₁ : MState ι) :
    mixedCoincProb balanced (ρ₀.m ⊗ₖ ρ₁.m) = (1 - (ρ₀.m * ρ₁.m).trace.re) / 2 := by
  rw [mixedCoincProb_product, balanced_T, balanced_R]; ring

/-- **HOM visibility for mixed photons** `= Re Tr(ρ₀ ρ₁)` (50:50, relative to `P_dist = 1/2`). -/
theorem hom_visibility_mixed (ρ₀ ρ₁ : MState ι) :
    (1 / 2 - mixedCoincProb balanced (ρ₀.m ⊗ₖ ρ₁.m)) / (1 / 2) = (ρ₀.m * ρ₁.m).trace.re := by
  rw [mixedCoincProb_product_balanced]; ring

/-- **Identical mixed photons**: the HOM visibility is the purity `Tr ρ²`. -/
theorem hom_visibility_identical (ρ : MState ι) :
    (1 / 2 - mixedCoincProb balanced (ρ.m ⊗ₖ ρ.m)) / (1 / 2) = (ρ.purity : ℝ) := by
  rw [hom_visibility_mixed, purity_eq_re_trace]

/-- **Heralded photons.** Two independent sources, each emitting the pure pair state `ψ`
(signal `d₁`, idler `d₂`), heralded by bucket detection of the idler: the HOM visibility between
the two heralded signal photons is `1 / K`, `K` the effective Schmidt number of `ψ`. Spectrally
pure heralded photons (`V = 1`) need a separable pair state (`effectiveSchmidtNumber_eq_one_iff`). -/
theorem hom_visibility_heralded {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
    (1 / 2 - mixedCoincProb balanced
        ((MState.pure ψ).traceRight.m ⊗ₖ (MState.pure ψ).traceRight.m)) / (1 / 2) =
      1 / effectiveSchmidtNumber ψ := by
  rw [hom_visibility_identical, effectiveSchmidtNumber, one_div_one_div]

end HOM

section ZWM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {κ : Type*} [Fintype κ]

/-- A fringe `A + Re(e^{iθ} z)` has visibility `|z| / A`. -/
theorem fringeVisibility_offset_add_re (A : ℝ) (z : ℂ) :
    fringeVisibility (fun θ : ℝ => A + (exp (θ * I) * z).re) = ‖z‖ / A := by
  have hG : IsGreatest (Set.range fun θ : ℝ => A + (exp (θ * I) * z).re) (A + ‖z‖) := by
    have h := isGreatest_re_exp_mul z
    refine ⟨?_, ?_⟩
    · obtain ⟨θ, hθ⟩ := h.1; exact ⟨θ, by simp only at hθ ⊢; rw [hθ]⟩
    · rintro _ ⟨θ, rfl⟩; have := h.2 ⟨θ, rfl⟩; simp only at this ⊢; linarith
  have hL : IsLeast (Set.range fun θ : ℝ => A + (exp (θ * I) * z).re) (A - ‖z‖) := by
    have h := isLeast_re_exp_mul z
    refine ⟨?_, ?_⟩
    · obtain ⟨θ, hθ⟩ := h.1; exact ⟨θ, by simp only at hθ ⊢; rw [hθ]; ring⟩
    · rintro _ ⟨θ, rfl⟩; have := h.2 ⟨θ, rfl⟩; simp only at this ⊢; linarith
  rw [fringeVisibility, hG.csSup_eq, hL.csInf_eq]
  ring_nf

/-- The ensemble-averaged fringe is `∑ w_k A_k + Re(e^{iθ} ∑ w_k z_k)`. -/
theorem detProb_ensemble (B : BeamSplitter) (α β : ℂ) (w : κ → ℝ) (φ₀ φ₁ : κ → H) (θ : ℝ) :
    ∑ k, w k * B.detProb (zwmState α β (φ₀ k) (φ₁ k) θ) 0 =
      ∑ k, w k * zwmOffset B α β (φ₀ k) (φ₁ k) +
        (exp (θ * I) * ∑ k, (w k : ℂ) * zwmAmp B α β (φ₀ k) (φ₁ k)).re := by
  simp only [detProb_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]

/-- **Visibility of an averaged ZWM fringe**: `V = |∑ w_k z_k| / ∑ w_k A_k`. -/
theorem visibility_ensemble (B : BeamSplitter) (α β : ℂ) (w : κ → ℝ) (φ₀ φ₁ : κ → H) :
    fringeVisibility (fun θ => ∑ k, w k * B.detProb (zwmState α β (φ₀ k) (φ₁ k) θ) 0) =
      ‖∑ k, (w k : ℂ) * zwmAmp B α β (φ₀ k) (φ₁ k)‖ /
        ∑ k, w k * zwmOffset B α β (φ₀ k) (φ₁ k) := by
  simp_rw [detProb_ensemble]
  exact fringeVisibility_offset_add_re _ _

/-- **Averaged ZWM, 50:50, equal amplitudes, unit states:** `V = |∑ w_k ⟪φ₀ k, φ₁ k⟫|`. -/
theorem visibility_ensemble_balanced (α β : ℂ) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (w : κ → ℝ)
    (hw1 : ∑ k, w k = 1) (φ₀ φ₁ : κ → H) (h₀ : ∀ k, ‖φ₀ k‖ = 1) (h₁ : ∀ k, ‖φ₁ k‖ = 1) :
    fringeVisibility (fun θ => ∑ k, w k * balanced.detProb (zwmState α β (φ₀ k) (φ₁ k) θ) 0) =
      ‖∑ k, (w k : ℂ) * ⟪φ₀ k, φ₁ k⟫‖ := by
  rw [visibility_ensemble]
  have h1 : normSq (balanced.e 0 0) = 1 / 2 := balanced_T
  have h2 : normSq (balanced.e 0 1) = 1 / 2 := by rw [BeamSplitter.normSq_e01, balanced_R]
  have hA : ∀ k, zwmOffset balanced α β (φ₀ k) (φ₁ k) = ‖α‖ ^ 2 := by
    intro k
    rw [zwmOffset, h1, h2, h₀, h₁, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← hαβ]
    ring
  set c : ℂ := 2 * (conj (balanced.e 0 0 * α) * (balanced.e 0 1 * β))
  have hz : ∀ k, zwmAmp balanced α β (φ₀ k) (φ₁ k) = c * ⟪φ₀ k, φ₁ k⟫ := by
    intro k; simp only [zwmAmp, c]; ring
  have hc : ‖c‖ = ‖α‖ ^ 2 := by
    have e1 : ‖balanced.e 0 0‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq]; exact h1
    have e2 : ‖balanced.e 0 1‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq]; exact h2
    have hprod : ‖balanced.e 0 0‖ * ‖balanced.e 0 1‖ = 1 / 2 := by
      have : (‖balanced.e 0 0‖ * ‖balanced.e 0 1‖) ^ 2 = (1 / 2) ^ 2 := by
        rw [mul_pow, e1, e2]; norm_num
      exact (pow_left_inj₀ (by positivity) (by norm_num) two_ne_zero).1 this
    simp only [c, norm_mul, Complex.norm_conj, Complex.norm_ofNat, ← hαβ]
    rw [show 2 * (‖balanced.e 0 0‖ * ‖α‖ * (‖balanced.e 0 1‖ * ‖α‖)) =
      2 * (‖balanced.e 0 0‖ * ‖balanced.e 0 1‖) * ‖α‖ ^ 2 by ring, hprod]
    ring
  simp only [hA, hz, ← Finset.sum_mul, hw1, one_mul]
  rw [show ∑ k, (w k : ℂ) * (c * ⟪φ₀ k, φ₁ k⟫) = c * ∑ k, (w k : ℂ) * ⟪φ₀ k, φ₁ k⟫ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, norm_mul, hc]
  have : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hα)
  field_simp

/-- **Averaging never raises the visibility**: `|∑ w_k ⟪φ₀ k, φ₁ k⟫| ≤ ∑ w_k |⟪φ₀ k, φ₁ k⟫|`. -/
theorem visibility_ensemble_le (α β : ℂ) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (φ₀ φ₁ : κ → H) (h₀ : ∀ k, ‖φ₀ k‖ = 1)
    (h₁ : ∀ k, ‖φ₁ k‖ = 1) :
    fringeVisibility (fun θ => ∑ k, w k * balanced.detProb (zwmState α β (φ₀ k) (φ₁ k) θ) 0) ≤
      ∑ k, w k * ‖⟪φ₀ k, φ₁ k⟫‖ := by
  rw [visibility_ensemble_balanced α β hαβ hα w hw1 φ₀ φ₁ h₀ h₁]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw k)]

end ZWM

end PhyslibQuantumOptics
