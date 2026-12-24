/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.LinearOptics.GeneralTwoPort

/-!
# Dispersive beam splitters and Hong–Ou–Mandel

## Model (assumptions, all explicit)

* A **dispersive lossless beam splitter** is a family `B x` of lossless beam splitters, one per
  internal mode `x` (frequency bin, say): splitting ratio and phases may depend on `x`. It does not
  mix internal modes. Port matrix `M x = (B x).U`, acted on both photons by `twoPhotonOutGen`.
* Two photons, one per input port, joint amplitude `Φ`, bucket coincidences (`HongOuMandel.lean`).

## Results

* `coincProb_dispersive` : with `T_x, R_x` the splitting ratios and
  `u_x = conj(B_x₀₀) B_x₀₁` (`|u_x|² = T_x R_x`),
  `P_c = ∑_{x,y} (T_x T_y |Φ x y|² + R_x R_y |Φ y x|²) - 2 Re⟪Φ̃, SΦ̃⟫`, `Φ̃ x y = conj(u_x) Φ x y`.
  Dispersion enters only through `u_x`: in the exchange term it acts like a spectral filter and
  phase on the port-`0` photon.
* `coincProb_dispersive_nondispersive` : a constant family recovers `coincProb_out`.
* `coincProb_out_symmetric` : indistinguishable photons (`Φ y x = Φ x y`) through a lossless
  splitter: `P_c = (T - R)² ‖Φ‖²` (zero iff 50:50).
* `coincProb_dispersive_ge` : with a mode-independent splitting ratio `T`, any dispersion gives
  `P_c ≥ (T - R)² ‖Φ‖²`: it can only fill the HOM dip, never deepen it.
* `twoPhotonOutGen_inputPhases`, `coincProb_outputPhases` : phases on the *input* ports are a
  change of the biphoton, `Φ x y ↦ ph₀(x) ph₁(y) Φ x y`; phases on the *output* ports drop out of
  coincidences. These hold for any (also lossy) mode-dependent two-port.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate Matrix

namespace PhyslibQuantumOptics

/-- `u = conj(B₀₀) B₀₁`; its phase is the reflection–transmission phase difference. -/
def BeamSplitter.crossAmp (B : BeamSplitter) : ℂ := conj (B.e 0 0) * B.e 0 1

theorem BeamSplitter.normSq_crossAmp (B : BeamSplitter) : normSq B.crossAmp = B.T * B.R := by
  rw [crossAmp, Complex.normSq_mul, Complex.normSq_conj, B.normSq_e01]; rfl

/-- From orthogonality of the columns: `conj(B₁₁) B₁₀ = -conj u`. -/
theorem BeamSplitter.conj_e11_mul_e10 (B : BeamSplitter) :
    conj (B.e 1 1) * B.e 1 0 = -conj B.crossAmp := by
  have h := congrArg conj B.col_orth
  simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h
  rw [crossAmp, map_mul, Complex.conj_conj]
  linear_combination h

variable {ι : Type*} [Fintype ι]

/-- Port matrices of a dispersive lossless splitter. -/
def dispMatrix (B : ι → BeamSplitter) : ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x => ((B x).U : Matrix (Fin 2) (Fin 2) ℂ)

/-- **HOM through a dispersive lossless splitter.** -/
theorem coincProb_dispersive (B : ι → BeamSplitter) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen (dispMatrix B) (inputState Φ)) =
      ∑ x, ∑ y, ((B x).T * (B y).T * normSq (Φ x y) + (B x).R * (B y).R * normSq (Φ y x)) -
        2 * (swapInner fun x y => conj (B x).crossAmp * Φ x y).re := by
  rw [coincProb_outGen_expand]
  have hcross : ∀ x y, conj (transAmp (dispMatrix B) x y) * reflAmp (dispMatrix B) x y =
      -((B x).crossAmp * conj (B y).crossAmp) := by
    intro x y
    have h := (B y).conj_e11_mul_e10
    change conj ((B x).e 0 0 * (B y).e 1 1) * ((B x).e 0 1 * (B y).e 1 0) = _
    calc conj ((B x).e 0 0 * (B y).e 1 1) * ((B x).e 0 1 * (B y).e 1 0)
        = (conj ((B x).e 0 0) * (B x).e 0 1) * (conj ((B y).e 1 1) * (B y).e 1 0) := by
          rw [map_mul]; ring
      _ = _ := by rw [h]; simp only [BeamSplitter.crossAmp]; ring
  have hT : ∀ x y, normSq (transAmp (dispMatrix B) x y) = (B x).T * (B y).T := by
    intro x y
    change normSq ((B x).e 0 0 * (B y).e 1 1) = _
    rw [Complex.normSq_mul, (B y).normSq_e11]; rfl
  have hR : ∀ x y, normSq (reflAmp (dispMatrix B) x y) = (B x).R * (B y).R := by
    intro x y
    change normSq ((B x).e 0 1 * (B y).e 1 0) = _
    rw [Complex.normSq_mul, (B x).normSq_e01]; rfl
  simp only [hcross, hT, hR, Finset.sum_add_distrib]
  have hre : ∑ x, ∑ y, 2 * (-((B x).crossAmp * conj (B y).crossAmp) *
      (conj (Φ x y) * Φ y x)).re =
      -(2 * (swapInner fun x y => conj (B x).crossAmp * Φ x y).re) := by
    simp only [swapInner, Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [map_mul, Complex.conj_conj, neg_mul, Complex.neg_re]
    ring_nf
  rw [hre]; ring

/-- A constant family is the ordinary (non-dispersive) beam splitter of `HongOuMandel.lean`. -/
theorem coincProb_dispersive_nondispersive (B : BeamSplitter) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen (dispMatrix fun _ : ι => B) (inputState Φ)) =
      coincProb (twoPhotonOut B (inputState Φ)) := rfl

theorem swapInner_symmetric (Φ : ι → ι → ℂ) (hΦ : ∀ x y, Φ y x = Φ x y) :
    swapInner Φ = (normSqAmp Φ : ℂ) := by
  simp only [swapInner, hΦ, normSqAmp, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

/-- **Perfectly indistinguishable photons** through a lossless splitter:
`P_c = (T - R)² ‖Φ‖²`, zero iff `T = R`. -/
theorem coincProb_out_symmetric (B : BeamSplitter) (Φ : ι → ι → ℂ)
    (hΦ : ∀ x y, Φ y x = Φ x y) :
    coincProb (twoPhotonOut B (inputState Φ)) = (B.T - B.R) ^ 2 * normSqAmp Φ := by
  rw [coincProb_out, swapInner_symmetric Φ hΦ, Complex.ofReal_re]; ring

/-- `‖Φ̃‖² = ∑ |u_x|² |Φ x y|²`. -/
private lemma normSqAmp_weighted (c : ι → ℂ) (Φ : ι → ι → ℂ) :
    normSqAmp (fun x y => c x * Φ x y) = ∑ x, ∑ y, normSq (c x) * normSq (Φ x y) := by
  simp only [normSqAmp, Complex.normSq_mul]

/-- **Dispersion only fills the dip.** If the splitting ratio is the same for every internal mode
(`T_x = T`), then for any reflection/transmission phases and any input,
`P_c ≥ (T - R)² ‖Φ‖²`, the coincidence rate of perfectly indistinguishable photons through the
non-dispersive splitter (`coincProb_out_symmetric`). -/
theorem coincProb_dispersive_ge (B : ι → BeamSplitter) (T : ℝ) (hT : ∀ x, (B x).T = T)
    (Φ : ι → ι → ℂ) :
    (T - (1 - T)) ^ 2 * normSqAmp Φ ≤ coincProb (twoPhotonOutGen (dispMatrix B) (inputState Φ)) := by
  have hR : ∀ x, (B x).R = 1 - T := fun x => by have := (B x).R_add_T; rw [hT x] at this; linarith
  rw [coincProb_dispersive]
  simp only [hT, hR]
  have hle := re_swapInner_le fun x y => conj (B x).crossAmp * Φ x y
  rw [normSqAmp_weighted] at hle
  simp only [Complex.normSq_conj, BeamSplitter.normSq_crossAmp, hT, hR] at hle
  have h1 : ∑ x, ∑ y, (T * T * normSq (Φ x y) + (1 - T) * (1 - T) * normSq (Φ y x)) =
      (T * T + (1 - T) * (1 - T)) * normSqAmp Φ := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, normSqAmp]
    rw [Finset.sum_comm (f := fun x y => normSq (Φ y x))]; ring
  have h2 : ∑ x, ∑ y, T * (1 - T) * normSq (Φ x y) = T * (1 - T) * normSqAmp Φ := by
    simp only [← Finset.mul_sum, normSqAmp]
  rw [h1]; rw [h2] at hle
  nlinarith [hle]

omit [Fintype ι] in
/-- Phases on the input ports act on the biphoton. -/
lemma inputState_rephase (ph : Fin 2 → ι → ℂ) (Φ : ι → ι → ℂ) (p₁ p₂ : Fin 2) (x y : ι) :
    ph p₁ x * ph p₂ y * inputState Φ (p₁, x) (p₂, y) =
      inputState (fun x y => ph 0 x * ph 1 y * Φ x y) (p₁, x) (p₂, y) := by
  fin_cases p₁ <;> fin_cases p₂ <;> simp [inputState] <;> ring

omit [Fintype ι] in
/-- **Input-port phases are a change of biphoton.** If `M x = M₀ x · diag(ph₀ x, ph₁ x)`, the
output equals that of `M₀` on the re-phased input `Φ x y ↦ ph₀(x) ph₁(y) Φ x y`. -/
theorem twoPhotonOutGen_inputPhases (M₀ : ι → Matrix (Fin 2) (Fin 2) ℂ) (ph : Fin 2 → ι → ℂ)
    (Φ : ι → ι → ℂ) :
    twoPhotonOutGen (fun x => M₀ x * Matrix.diagonal fun p => ph p x) (inputState Φ) =
      twoPhotonOutGen M₀ (inputState fun x y => ph 0 x * ph 1 y * Φ x y) := by
  funext a b
  simp only [twoPhotonOutGen, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [← inputState_rephase]; ring

/-- **Output-port phases drop out of coincidences.** If `M x = diag(ph₀ x, ph₁ x) · M₀ x` with
unit-modulus phases, coincidences are those of `M₀`. -/
theorem coincProb_outputPhases (M₀ : ι → Matrix (Fin 2) (Fin 2) ℂ) (ph : Fin 2 → ι → ℂ)
    (hph : ∀ p x, normSq (ph p x) = 1) (Ψ : TwoPhoton ι) :
    coincProb (twoPhotonOutGen (fun x => Matrix.diagonal (fun p => ph p x) * M₀ x) Ψ) =
      coincProb (twoPhotonOutGen M₀ Ψ) := by
  have h : ∀ a b, twoPhotonOutGen (fun x => Matrix.diagonal (fun p => ph p x) * M₀ x) Ψ a b =
      ph a.1 a.2 * ph b.1 b.2 * twoPhotonOutGen M₀ Ψ a b := by
    intro a b
    simp only [twoPhotonOutGen, Matrix.diagonal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    ring
  simp only [coincProb, h, Complex.normSq_mul, hph, one_mul]

end PhyslibQuantumOptics
