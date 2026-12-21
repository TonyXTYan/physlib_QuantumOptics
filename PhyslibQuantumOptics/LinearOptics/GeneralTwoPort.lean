/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.LinearOptics.HongOuMandel

/-!
# Hong–Ou–Mandel through a general linear two-port

`HongOuMandel.lean` treats a lossless beam splitter that acts the same way on every internal mode.
Here the two-port is any family of `2 × 2` matrices `M x`, one per internal mode `x`:

* `M x` need not be unitary: a **lossy** splitter (`LossyBeamSplitter.lean`), where the missing
  norm is the probability of absorption or scattering into other modes;
* `M x` may depend on `x`: a **dispersive** splitter (`DispersiveBeamSplitter.lean`), e.g. a
  frequency-dependent splitting ratio or reflection phase.

A photon in internal mode `x` entering port `p` leaves port `q` with amplitude `M x q p`; internal
modes are not mixed (the splitter is diagonal in `x`). This is first quantised: the output
`twoPhotonOutGen M Ψ` is the (unnormalised, if lossy) amplitude of both photons still being in the
two output ports.

## Results

* `twoPhotonOutGen_const` : for a constant unitary this is `twoPhotonOut`.
* `coincProb_outGen` : one photon per input port, joint amplitude `Φ`:
  `P_c = ∑_{x,y} |a(x,y) Φ x y + b(x,y) Φ y x|²` with `a = M x 0 0 · M y 1 1` (both transmitted)
  and `b = M x 0 1 · M y 1 0` (both reflected). This is the coincidence amplitude of the port-`0`
  photon in mode `x` and the port-`1` photon in mode `y`.
* `coincProb_outGen_expand` : `P_c = ∑ (|a|²|Φ x y|² + |b|²|Φ y x|² + 2 Re(conj a · b · conj(Φ x y) Φ y x))`.
* `coincProb_outGen_ge`, `coincProb_outGen_le` : `∑ (|a||Φ x y| - |b||Φ y x|)² ≤ P_c ≤ ∑ (|a||Φ x y| + |b||Φ y x|)²`.
* `coincProb_outGen_const` : constant `M`: `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`.
* `norm_swapInner_le`, `re_swapInner_le` : `|⟪Φ, SΦ⟫| ≤ ‖Φ‖²`.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate

namespace PhyslibQuantumOptics

variable {ι : Type*} [Fintype ι]

/-- A mode-dependent linear two-port acting on both photons: the photon in internal mode `x`
sees the port matrix `M x` (`M x q p`: from input port `p` to output port `q`). -/
def twoPhotonOutGen (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Ψ : TwoPhoton ι) : TwoPhoton ι :=
  fun a b => ∑ p₁, ∑ p₂, M a.2 a.1 p₁ * M b.2 b.1 p₂ * Ψ (p₁, a.2) (p₂, b.2)

omit [Fintype ι] in
/-- A constant unitary two-port is the lossless, non-dispersive beam splitter. -/
theorem twoPhotonOutGen_const (B : BeamSplitter) (Ψ : TwoPhoton ι) :
    twoPhotonOutGen (fun _ => (B.U : Matrix (Fin 2) (Fin 2) ℂ)) Ψ = twoPhotonOut B Ψ := rfl

/-- Both-transmitted amplitude `a(x, y) = M x 0 0 · M y 1 1` (port-`0` photon in mode `x`,
port-`1` photon in mode `y`). -/
def transAmp (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ := M x 0 0 * M y 1 1

/-- Both-reflected amplitude `b(x, y) = M x 0 1 · M y 1 0`. -/
def reflAmp (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ := M x 0 1 * M y 1 0

omit [Fintype ι] in
lemma twoPhotonOutGen_inputState_01 (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ)
    (x y : ι) :
    twoPhotonOutGen M (inputState Φ) (0, x) (1, y) =
      (Real.sqrt 2 : ℂ)⁻¹ * (transAmp M x y * Φ x y + reflAmp M x y * Φ y x) := by
  simp [twoPhotonOutGen, inputState, Fin.sum_univ_two, transAmp, reflAmp]; ring

omit [Fintype ι] in
lemma twoPhotonOutGen_inputState_10 (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ)
    (x y : ι) :
    twoPhotonOutGen M (inputState Φ) (1, x) (0, y) =
      (Real.sqrt 2 : ℂ)⁻¹ * (transAmp M y x * Φ y x + reflAmp M y x * Φ x y) := by
  simp [twoPhotonOutGen, inputState, Fin.sum_univ_two, transAmp, reflAmp]; ring

private lemma normSq_inv_sqrt_two' : normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **Coincidences through a general two-port.**
`P_c = ∑_{x,y} |a(x,y) Φ x y + b(x,y) Φ y x|²`. -/
theorem coincProb_outGen (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen M (inputState Φ)) =
      ∑ x, ∑ y, normSq (transAmp M x y * Φ x y + reflAmp M x y * Φ y x) := by
  set g : ι → ι → ℝ := fun x y => normSq (transAmp M x y * Φ x y + reflAmp M x y * Φ y x)
  have h1 : coincProb (twoPhotonOutGen M (inputState Φ)) = ∑ x, ∑ y, (g x y / 2 + g y x / 2) := by
    simp only [coincProb, twoPhotonOutGen_inputState_01, twoPhotonOutGen_inputState_10, map_mul,
      normSq_inv_sqrt_two', g]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun x y => g y x)]; ring

/-- `|u + v|² = |u|² + |v|² + 2 Re(conj u · v)`. -/
private lemma normSq_add' (u v : ℂ) : normSq (u + v) = normSq u + normSq v + 2 * (conj u * v).re := by
  rw [Complex.normSq_add]
  have : (u * conj v).re = (conj u * v).re := by
    rw [← Complex.conj_re]; simp [mul_comm]
  rw [this]

/-- Expanded form: `P_c = ∑ (|a|²|Φ x y|² + |b|²|Φ y x|² + 2 Re(conj a · b · conj(Φ x y) Φ y x))`. -/
theorem coincProb_outGen_expand (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen M (inputState Φ)) =
      ∑ x, ∑ y, (normSq (transAmp M x y) * normSq (Φ x y) +
        normSq (reflAmp M x y) * normSq (Φ y x) +
        2 * (conj (transAmp M x y) * reflAmp M x y * (conj (Φ x y) * Φ y x)).re) := by
  rw [coincProb_outGen]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [normSq_add', Complex.normSq_mul, Complex.normSq_mul, map_mul]
  congr 3; ring

private lemma normSq_add_ge (u v : ℂ) : (‖u‖ - ‖v‖) ^ 2 ≤ normSq (u + v) := by
  rw [Complex.normSq_eq_norm_sq]
  have h := abs_norm_sub_norm_le u (-v)
  rw [norm_neg, sub_neg_eq_add] at h
  have h0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  calc (‖u‖ - ‖v‖) ^ 2 = |‖u‖ - ‖v‖| ^ 2 := (sq_abs _).symm
    _ ≤ ‖u + v‖ ^ 2 := by gcongr

private lemma normSq_add_le (u v : ℂ) : normSq (u + v) ≤ (‖u‖ + ‖v‖) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  gcongr
  exact norm_add_le u v

/-- Lower bound: `P_c ≥ ∑ (|a||Φ x y| - |b||Φ y x|)²`. Each pair of modes contributes at least the
square of the difference of its two paths' moduli, whatever the phases. -/
theorem coincProb_outGen_ge (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
    ∑ x, ∑ y, (‖transAmp M x y‖ * ‖Φ x y‖ - ‖reflAmp M x y‖ * ‖Φ y x‖) ^ 2 ≤
      coincProb (twoPhotonOutGen M (inputState Φ)) := by
  rw [coincProb_outGen]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have := normSq_add_ge (transAmp M x y * Φ x y) (reflAmp M x y * Φ y x)
  simpa only [norm_mul] using this

/-- Upper bound: `P_c ≤ ∑ (|a||Φ x y| + |b||Φ y x|)²`. -/
theorem coincProb_outGen_le (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen M (inputState Φ)) ≤
      ∑ x, ∑ y, (‖transAmp M x y‖ * ‖Φ x y‖ + ‖reflAmp M x y‖ * ‖Φ y x‖) ^ 2 := by
  rw [coincProb_outGen]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have := normSq_add_le (transAmp M x y * Φ x y) (reflAmp M x y * Φ y x)
  simpa only [norm_mul] using this

/-- **Constant two-port** (lossy or lossless, no dispersion):
`P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a · b) Re⟪Φ, SΦ⟫`, with `a = M₀₀ M₁₁`, `b = M₀₁ M₁₀`. -/
theorem coincProb_outGen_const (M : Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
    coincProb (twoPhotonOutGen (fun _ => M) (inputState Φ)) =
      (normSq (M 0 0 * M 1 1) + normSq (M 0 1 * M 1 0)) * normSqAmp Φ +
        2 * (conj (M 0 0 * M 1 1) * (M 0 1 * M 1 0)).re * (swapInner Φ).re := by
  rw [coincProb_outGen_expand]
  simp only [transAmp, reflAmp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x y => normSq (Φ y x))]
  have hre : ∑ x, ∑ y, (conj (M 0 0 * M 1 1) * (M 0 1 * M 1 0) * (conj (Φ x y) * Φ y x)).re =
      (conj (M 0 0 * M 1 1) * (M 0 1 * M 1 0) * swapInner Φ).re := by
    simp only [swapInner, Finset.mul_sum, Complex.re_sum]
  rw [hre, Complex.mul_re (conj (M 0 0 * M 1 1) * (M 0 1 * M 1 0)), swapInner_im, mul_zero,
    sub_zero, normSqAmp]
  ring

/-- `|conj(Φ x y) Φ y x| ≤ (|Φ x y|² + |Φ y x|²) / 2`, summed: `|⟪Φ, SΦ⟫| ≤ ‖Φ‖²`. -/
theorem norm_swapInner_le (Φ : ι → ι → ℂ) : ‖swapInner Φ‖ ≤ normSqAmp Φ := by
  have h : ∀ x y, ‖conj (Φ x y) * Φ y x‖ ≤ (normSq (Φ x y) + normSq (Φ y x)) / 2 := by
    intro x y
    rw [norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖Φ x y‖ - ‖Φ y x‖)]
  calc ‖swapInner Φ‖ ≤ ∑ x, ∑ y, ‖conj (Φ x y) * Φ y x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, (normSq (Φ x y) + normSq (Φ y x)) / 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = normSqAmp Φ := by
        simp only [Finset.sum_div, Finset.sum_add_distrib, normSqAmp]
        rw [Finset.sum_comm (f := fun x y => normSq (Φ y x) / 2)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring

theorem re_swapInner_le (Φ : ι → ι → ℂ) : (swapInner Φ).re ≤ normSqAmp Φ :=
  (re_le_norm _).trans (norm_swapInner_le Φ)

theorem neg_normSqAmp_le_re_swapInner (Φ : ι → ι → ℂ) : -normSqAmp Φ ≤ (swapInner Φ).re := by
  have := neg_le_of_abs_le ((abs_re_le_norm (swapInner Φ)).trans (norm_swapInner_le Φ))
  exact this

end PhyslibQuantumOptics
