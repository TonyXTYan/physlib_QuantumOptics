/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Lines
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Line amplitudes of a pulse train (Poisson summation)

Build a pulse train from one pulse `g`: pulse `m` is delayed by `m T` and its carrier is
advanced by the phase `m Δφ`, `Δφ = 2π f_ceo T`,

  `E t = ∑ₘ exp(2π i f_ceo m T) g (t - m T)`   (`pulseTrain g T f_ceo`).

Poisson summation turns this sum over pulses into a sum over comb lines,

  `E t = ∑ₙ (1/T) ĝ(fₙ) exp(2π i fₙ t)`,   `fₙ = n f_rep + f_ceo`, `f_rep = 1/T`,

with `ĝ ν = ∫ g t exp(-2π i ν t) dt` (Mathlib's `𝓕`). So the comb's envelope is the spectrum
of a single pulse, sampled at the lines and scaled by `f_rep`.

## Model (assumptions, all explicit)

* `0 < T`; `g` continuous.
* The single pulse is localised: `g =O(|t|^(-b))` at infinity for some `b > 1`.
* For the line expansion, the sampled spectrum is summable: `Summable (n ↦ ĝ(fₙ))`. This does
  not follow from the decay of `g`; it follows from `ĝ = O(|ν|^(-c))`, `c > 1`
  (`summable_fourier_combLine`), and so from a `C²` pulse with `g, g', g''` integrable
  (`summable_fourier_combLine_of_contDiff`).

## Results

* `pulseTrain_quasiPeriodic`: the train is quasi-periodic with phase step `2π f_ceo T`
  (no hypotheses on `g`).
* `fourier_scaledEnvelope`: the Fourier transform of the rescaled, offset-free pulse.
* `pulseTrain_eq_tsum_lines`: the line expansion above;
  `pulseTrain_eq_tsum_lines_of_contDiff`: the same for a `C²` pulse, no spectral hypothesis.
* `lineCoeff_pulseTrain`: the Fourier line amplitude of `Lines.lean` is `cₙ = (1/T) ĝ(fₙ)`
  (only continuity and decay of `g`), so the two descriptions of the comb agree;
  `continuous_pulseTrain`, `pulseTrain_hasSum_lines`.
* `pulseTrain_hasSum_norm_sq`: mean power `(1/T) ∫₀ᵀ |E|² = ∑ₙ |ĝ(fₙ)/T|²`.

All results are fully proved (no `sorry`, no extra axioms).
-/

namespace PhyslibQuantumOptics

open Complex Real MeasureTheory Filter Asymptotics
open scoped FourierTransform

noncomputable section

/-- A pulse train built from one pulse `g`: pulse `m` sits at `m T` with carrier phase
`2π f_ceo m T = m Δφ`. -/
def pulseTrain (g : ℝ → ℂ) (T fceo t : ℝ) : ℂ :=
  ∑' m : ℤ, tone fceo (m * T) * g (t - m * T)

/-- The pulse train is quasi-periodic with period `T` and phase step `2π f_ceo T`. -/
theorem pulseTrain_quasiPeriodic (g : ℝ → ℂ) (T fceo : ℝ) :
    QuasiPeriodic (pulseTrain g T fceo) T (2 * π * fceo * T) := fun t => by
  show ∑' m : ℤ, tone fceo (m * T) * g (t + T - m * T)
      = Complex.exp (((2 * π * fceo * T : ℝ) : ℂ) * I)
        * ∑' m : ℤ, tone fceo (m * T) * g (t - m * T)
  rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1
  funext m
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  rw [show t + T - (m + 1) * T = t - m * T by ring, add_mul, one_mul, tone_add_time]
  change _ = tone fceo T * _
  ring

lemma tone_neg_freq (f s : ℝ) : tone (-f) s = tone f (-s) := by
  unfold tone
  congr 1
  push_cast
  ring

/-- The pulse in units of `T`, with the offset tone removed: `x ↦ exp(-2π i f_ceo T x) g(T x)`. -/
def scaledEnvelope (g : ℝ → ℂ) (T fceo x : ℝ) : ℂ := tone (-fceo) (T * x) * g (T * x)

/-- `𝓕` of the rescaled, offset-free pulse is the pulse spectrum shifted by `f_ceo`:
`𝓕 H ν = (1/T) ĝ(ν/T + f_ceo)`. -/
lemma fourier_scaledEnvelope (g : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (fceo ν : ℝ) :
    𝓕 (scaledEnvelope g T fceo) ν = (T : ℂ)⁻¹ * 𝓕 g (ν * (1 / T) + fceo) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set k : ℝ → ℂ := fun s => Complex.exp (↑(-2 * π * s * (ν * (1 / T) + fceo)) * I) • g s
    with hk
  have : (fun v : ℝ => Complex.exp (↑(-2 * π * v * ν) * I) • scaledEnvelope g T fceo v)
      = fun v => k (T * v) := by
    funext v
    simp only [hk, smul_eq_mul, scaledEnvelope, tone, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  rw [this, Measure.integral_comp_mul_left k T, abs_inv, abs_of_pos hT, Complex.real_smul,
    Complex.ofReal_inv]

/-- The rescaled, offset-free pulse is continuous when the pulse is. -/
lemma continuous_scaledEnvelope {g : ℝ → ℂ} (hc : Continuous g) (T fceo : ℝ) :
    Continuous (scaledEnvelope g T fceo) :=
  ((continuous_tone _).comp (continuous_const.mul continuous_id)).mul
    (hc.comp (continuous_const.mul continuous_id))

/-- The rescaled, offset-free pulse keeps the decay `O(|x|^(-b))` of the pulse. -/
lemma scaledEnvelope_isBigO {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
    (hg : g =O[cocompact ℝ] (|·| ^ (-b))) :
    scaledEnvelope g T fceo =O[cocompact ℝ] (|·| ^ (-b)) := by
  have hgT : (fun x : ℝ => g (T * x)) =O[cocompact ℝ] (|·| ^ (-b)) := by
    have h1 := hg.comp_tendsto (tendsto_cocompact_mul_left₀ hT.ne')
    refine h1.trans ?_
    have : ((fun x : ℝ => |x| ^ (-b)) ∘ fun x : ℝ => T * x)
        = fun x => |T| ^ (-b) * |x| ^ (-b) := by
      funext x
      simp only [Function.comp_apply, abs_mul]
      exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    rw [this]
    exact isBigO_const_mul_self _ _ _
  exact (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
    simp [scaledEnvelope])).trans hgT

/-- Periodising the rescaled envelope gives back the train, up to the offset tone:
`∑ₘ H(t/T + m) = exp(-2π i f_ceo t) E t`. -/
lemma tsum_scaledEnvelope (g : ℝ → ℂ) {T : ℝ} (hT : T ≠ 0) (fceo t : ℝ) :
    ∑' n : ℤ, scaledEnvelope g T fceo (t / T + n)
      = tone (-fceo) t * pulseTrain g T fceo t := by
  rw [pulseTrain, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext n
  simp only [Equiv.neg_apply, scaledEnvelope]
  push_cast
  rw [show T * (t / T + -(n : ℝ)) = t + -(n * T) by field_simp, tone_add_time,
    tone_neg_freq fceo (-(n * T)), neg_neg, ← sub_eq_add_neg]
  ring

/-- **Comb line amplitudes (Poisson summation).** For a localised pulse `g` whose spectrum is
summable on the comb lines, the pulse train is the sum of its lines with amplitudes
`f_rep · ĝ(fₙ)`:
`∑ₘ exp(2π i f_ceo m T) g (t - m T) = ∑ₙ (1/T) ĝ(fₙ) exp(2π i fₙ t)`. -/
theorem pulseTrain_eq_tsum_lines {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
    (hc : Continuous g) (hb : 1 < b) (hg : g =O[cocompact ℝ] (|·| ^ (-b)))
    (hs : Summable fun n : ℤ => 𝓕 g (combLine (1 / T) fceo n)) (t : ℝ) :
    pulseTrain g T fceo t
      = ∑' n : ℤ, (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n)
          * tone (combLine (1 / T) fceo n) t := by
  have hHc := continuous_scaledEnvelope hc T fceo
  have hH := scaledEnvelope_isBigO fceo hT hg
  have hFH : (fun n : ℤ => 𝓕 (scaledEnvelope g T fceo) n)
      = fun n : ℤ => (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n) :=
    funext fun n => fourier_scaledEnvelope g hT fceo n
  have hHs : Summable fun n : ℤ => 𝓕 (scaledEnvelope g T fceo) n := by
    rw [hFH]; exact hs.mul_left _
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hHc hb hH hHs (t / T)
  -- left side: the periodised envelope is `exp(-2π i f_ceo t)` times the pulse train
  have hL := tsum_scaledEnvelope g hT.ne' fceo t
  -- right side: Fourier modes in `t / T` are the comb lines, up to the same offset tone
  have h1 : tone (-fceo) t * tone fceo t = 1 := by
    rw [← tone_add_freq, neg_add_cancel, tone_zero_freq]
  have key : ∀ A E : ℂ, A * E = tone (-fceo) t * (A * (tone fceo t * E)) := fun A E => by
    rw [mul_left_comm A, ← mul_assoc, h1, one_mul]
  have hR : ∑' n : ℤ, 𝓕 (scaledEnvelope g T fceo) n * fourier n ((t / T : ℝ) : UnitAddCircle)
      = tone (-fceo) t * ∑' n : ℤ, (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n)
          * tone (combLine (1 / T) fceo n) t := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    have hf : fourier n ((t / T : ℝ) : UnitAddCircle) = Complex.exp (2 * π * I * n * t / T) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [fourier_scaledEnvelope g hT, hf, tone_combLine_eq]
    exact key _ _
  have htone : tone (-fceo) t ≠ 0 := fun h => by simpa [h] using norm_tone (-fceo) t
  exact mul_left_cancel₀ htone (hL.symm.trans (hP.trans hR))

/-! ## Closing the two open links

1. *Summability of `ĝ(fₙ)` is not a consequence of `g = O(|t|^(-b))`.* A continuous, compactly
   supported pulse can have a periodisation whose Fourier series does not converge absolutely,
   and then `∑ₙ ĝ(fₙ)` diverges. So a condition on the spectrum (equivalently, on the smoothness
   of `g`) is needed. We prove the two natural ones:
   * `summable_fourier_combLine`: `ĝ = O(|ν|^(-c))`, `c > 1`, gives summability on any comb;
   * `fourier_isBigO_of_contDiff_two`: a `C²` pulse with `g, g', g''` integrable has
     `ĝ = O(|ν|^(-2))` (integration by parts twice).
   With the second, `pulseTrain_eq_tsum_lines_of_contDiff` has no spectral hypothesis left.
2. *Step 1's line amplitudes are step 2's.* `lineCoeff_pulseTrain`: for any continuous pulse with
   `g = O(|t|^(-b))`, `b > 1` (no summability needed), the Fourier coefficient of the train is
   `cₙ = f_rep · ĝ(fₙ)`. Consequences: the train is continuous (`continuous_pulseTrain`), the
   line expansion of `Lines.lean` applies to it (`pulseTrain_hasSum_lines`), and Parseval gives
   the mean power as `∑ₙ f_rep² |ĝ(fₙ)|²` (`pulseTrain_hasSum_norm_sq`).
-/

/-- The offset frequency of the train `pulseTrain g T f_ceo` is `f_ceo`. -/
lemma offsetFreq_two_pi_mul {T : ℝ} (hT : T ≠ 0) (fceo : ℝ) :
    offsetFreq T (2 * π * fceo * T) = fceo := by
  unfold offsetFreq
  field_simp

/-- Along the integers, `|n/T + a|^(-c) = O(|n|^(-c))`. -/
lemma isBigO_abs_combLine_rpow {T : ℝ} (hT : 0 < T) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (fun n : ℤ => |combLine (1 / T) a n| ^ (-c)) =O[cofinite]
      (fun n : ℤ => |(n : ℝ)| ^ (-c)) := by
  have hev : ∀ᶠ n : ℤ in cofinite, 2 * T * |a| < |(n : ℝ)| :=
    Int.tendsto_coe_cofinite.eventually
      (by simpa only [Real.norm_eq_abs] using
        tendsto_norm_cocompact_atTop.eventually_gt_atTop (2 * T * |a|))
  refine IsBigO.of_bound ((2 * T) ^ c) ?_
  filter_upwards [hev] with n hn
  have h2T : 0 < 2 * T := by positivity
  have hpos : 0 < |(n : ℝ)| / (2 * T) :=
    div_pos (lt_of_le_of_lt (by positivity) hn) h2T
  have hlow : |(n : ℝ)| / (2 * T) ≤ |combLine (1 / T) a n| := by
    unfold combLine
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * (1 / T)) (-a)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (one_div_pos.mpr hT)] at h1
    have ha : |a| ≤ |(n : ℝ)| / (2 * T) := by
      rw [le_div_iff₀ h2T]; linarith
    have hsplit : |(n : ℝ)| * (1 / T) = |(n : ℝ)| / (2 * T) + |(n : ℝ)| / (2 * T) := by
      field_simp; ring
    linarith
  have e1 : ‖|combLine (1 / T) a n| ^ (-c)‖ = |combLine (1 / T) a n| ^ (-c) :=
    Real.norm_of_nonneg (by positivity)
  have e2 : ‖|(n : ℝ)| ^ (-c)‖ = |(n : ℝ)| ^ (-c) := Real.norm_of_nonneg (by positivity)
  rw [e1, e2]
  calc |combLine (1 / T) a n| ^ (-c) ≤ (|(n : ℝ)| / (2 * T)) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
    _ = (2 * T) ^ c * |(n : ℝ)| ^ (-c) := by
        rw [Real.div_rpow (abs_nonneg _) h2T.le, Real.rpow_neg h2T.le, div_inv_eq_mul, mul_comm]

/-- The comb lines `fₙ = n/T + a` leave every compact set: `n ↦ fₙ` tends to `cocompact ℝ`. -/
lemma tendsto_combLine_cocompact {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Tendsto (fun n : ℤ => combLine (1 / T) a n) cofinite (cocompact ℝ) :=
  ((Homeomorph.addRight a).isClosedEmbedding.tendsto_cocompact.comp
    (tendsto_cocompact_mul_right₀ (one_div_ne_zero hT.ne'))).comp Int.tendsto_coe_cofinite

/-- **Link 1, spectral form.** If the pulse spectrum decays as `|ν|^(-c)` with `c > 1`, its
samples on any comb `fₙ = n/T + f_ceo` are summable. -/
theorem summable_fourier_combLine {g : ℝ → ℂ} {T c : ℝ} (fceo : ℝ) (hT : 0 < T) (hc : 1 < c)
    (hF : 𝓕 g =O[cocompact ℝ] (|·| ^ (-c))) :
    Summable fun n : ℤ => 𝓕 g (combLine (1 / T) fceo n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow hc)
    ((hF.comp_tendsto (tendsto_combLine_cocompact hT fceo)).trans
      (isBigO_abs_combLine_rpow hT fceo (by linarith)))

/-- A `C²` pulse with `g, g', g''` integrable has spectrum `ĝ = O(|ν|^(-2))`. -/
theorem fourier_isBigO_of_contDiff_two {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hint : ∀ k ≤ 2, Integrable (iteratedDeriv k g)) :
    𝓕 g =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  set C : ℝ := (∫ v, ‖g v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 g v‖ with hCdef
  have hC : 0 ≤ C :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
  refine IsBigO.of_bound C ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with u hu
  have hu0 : u ≠ 0 := norm_pos_iff.mp hu
  have hu2 : 0 < u ^ 2 := by positivity
  have hb := Real.one_add_sq_mul_norm_fourier_le hg hint u
  have h1 : ‖𝓕 g u‖ ≤ C / (1 + u ^ 2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hb
  rw [Real.norm_eq_abs (|u| ^ (-2 : ℝ)), abs_of_nonneg (by positivity),
    Real.rpow_neg (abs_nonneg u), Real.rpow_two, sq_abs]
  calc ‖𝓕 g u‖ ≤ C / (1 + u ^ 2) := h1
    _ ≤ C / u ^ 2 := div_le_div_of_nonneg_left hC hu2 (by linarith)
    _ = C * (u ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **Link 1, smoothness form.** A `C²` pulse with `g, g', g''` integrable has summable line
samples `ĝ(fₙ)` on any comb. -/
theorem summable_fourier_combLine_of_contDiff {g : ℝ → ℂ} {T : ℝ} (fceo : ℝ) (hT : 0 < T)
    (hg : ContDiff ℝ 2 g) (hint : ∀ k ≤ 2, Integrable (iteratedDeriv k g)) :
    Summable fun n : ℤ => 𝓕 g (combLine (1 / T) fceo n) :=
  summable_fourier_combLine fceo hT one_lt_two (fourier_isBigO_of_contDiff_two hg hint)

/-- **Comb line amplitudes, smooth pulse.** `pulseTrain_eq_tsum_lines` with the spectral
summability hypothesis replaced by smoothness of the pulse: `g` is `C²`, `g, g', g''` are
integrable and `g = O(|t|^(-b))`, `b > 1`. -/
theorem pulseTrain_eq_tsum_lines_of_contDiff {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
    (hg : ContDiff ℝ 2 g) (hint : ∀ k ≤ 2, Integrable (iteratedDeriv k g)) (hb : 1 < b)
    (hdec : g =O[cocompact ℝ] (|·| ^ (-b))) (t : ℝ) :
    pulseTrain g T fceo t
      = ∑' n : ℤ, (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n)
          * tone (combLine (1 / T) fceo n) t :=
  pulseTrain_eq_tsum_lines fceo hT hg.continuous hb hdec
    (summable_fourier_combLine_of_contDiff fceo hT hg hint) t

section Link2

variable {g : ℝ → ℂ} {T b : ℝ}

/-- The rescaled envelope as a continuous map. -/
def scaledEnvelopeCM (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ) :=
  ⟨scaledEnvelope g T fceo, continuous_scaledEnvelope hc T fceo⟩

/-- Local uniform summability of the integer translates of the rescaled envelope. -/
lemma summable_norm_restrict_scaledEnvelope (fceo : ℝ) (hT : 0 < T) (hc : Continuous g)
    (hb : 1 < b) (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (K : TopologicalSpace.Compacts ℝ) :
    Summable fun m : ℤ =>
      ‖((scaledEnvelopeCM hc T fceo).comp (ContinuousMap.addRight (m : ℝ))).restrict K‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow hb)
    ((isBigO_norm_restrict_cocompact (scaledEnvelopeCM hc T fceo) (zero_lt_one.trans hb)
      (scaledEnvelope_isBigO fceo hT hg) K).comp_tendsto Int.tendsto_coe_cofinite)

/-- The periodised rescaled envelope, a continuous `1`-periodic function. -/
def periodisedEnvelope (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ) :=
  ∑' m : ℤ, (scaledEnvelopeCM hc T fceo).comp (ContinuousMap.addRight (m : ℝ))

lemma periodisedEnvelope_apply (fceo : ℝ) (hT : 0 < T) (hc : Continuous g) (hb : 1 < b)
    (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (x : ℝ) :
    periodisedEnvelope hc T fceo x = tone (-fceo) (T * x) * pulseTrain g T fceo (T * x) := by
  rw [periodisedEnvelope, ← ContinuousMap.tsum_apply
    (ContinuousMap.summable_of_locally_summable_norm
      (summable_norm_restrict_scaledEnvelope fceo hT hc hb hg)),
    ← tsum_scaledEnvelope g hT.ne' fceo (T * x), mul_div_cancel_left₀ x hT.ne']
  rfl

/-- **The pulse train is continuous** (for a continuous pulse with `g = O(|t|^(-b))`, `b > 1`):
`E t = exp(2π i f_ceo t) · P(t/T)` with `P` the periodised envelope. -/
theorem continuous_pulseTrain (fceo : ℝ) (hT : 0 < T) (hc : Continuous g) (hb : 1 < b)
    (hg : g =O[cocompact ℝ] (|·| ^ (-b))) : Continuous (pulseTrain g T fceo) := by
  have h : pulseTrain g T fceo = fun t => tone fceo t * periodisedEnvelope hc T fceo (t / T) := by
    funext t
    rw [periodisedEnvelope_apply fceo hT hc hb hg, mul_div_cancel₀ t hT.ne', ← mul_assoc,
      ← tone_add_freq, add_neg_cancel, tone_zero_freq, one_mul]
  rw [h]
  exact (continuous_tone _).mul
    ((periodisedEnvelope hc T fceo).continuous.comp (continuous_id.div_const T))

/-- On the unit circle, `exp(-2π i n x) · exp(-2π i f_ceo T x) = exp(-2π i fₙ (T x))`. -/
lemma fourier_neg_mul_tone {T : ℝ} (hT : T ≠ 0) (fceo x : ℝ) (n : ℤ) :
    fourier (-n) (x : UnitAddCircle) * tone (-fceo) (T * x)
      = tone (-combLine (1 / T) fceo n) (T * x) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  rw [fourier_coe_apply]
  simp only [tone, combLine, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **Link 2: step 1's line amplitudes are step 2's.** For a continuous pulse with
`g = O(|t|^(-b))`, `b > 1`, the Fourier line amplitude of the train (`lineCoeff`, step 1) is the
sampled pulse spectrum times `f_rep` (step 2): `cₙ = (1/T) ĝ(fₙ)`, `fₙ = n/T + f_ceo`. No
summability is assumed. -/
theorem lineCoeff_pulseTrain (fceo : ℝ) (hT : 0 < T) (hc : Continuous g) (hb : 1 < b)
    (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (n : ℤ) :
    lineCoeff (pulseTrain g T fceo) T (2 * π * fceo * T) n
      = (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n) := by
  have hnorm := summable_norm_restrict_scaledEnvelope fceo hT hc hb hg
  have key := Real.fourierCoeff_tsum_comp_add hnorm n
  have hF : 𝓕 (scaledEnvelopeCM hc T fceo : ℝ → ℂ) n
      = (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n) :=
    fourier_scaledEnvelope g hT fceo n
  rw [← hF, ← key, fourierCoeff_eq_intervalIntegral _ n 0, lineCoeff,
    offsetFreq_two_pi_mul hT.ne' fceo]
  -- substitute `t = T x` on the left
  have hsub : ∫ t in (0 : ℝ)..T, tone (-combLine (1 / T) fceo n) t * pulseTrain g T fceo t
      = T • ∫ x in (0 : ℝ)..1,
          tone (-combLine (1 / T) fceo n) (T * x) * pulseTrain g T fceo (T * x) := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun t => tone (-combLine (1 / T) fceo n) t * pulseTrain g T fceo t) hT.ne'
      (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at h
    rw [h, smul_inv_smul₀ hT.ne']
  rw [hsub, smul_smul, one_div_mul_cancel hT.ne', div_one, zero_add]
  simp only [one_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hP : (Function.Periodic.lift
      ((scaledEnvelopeCM hc T fceo).periodic_tsum_comp_add_zsmul 1)) (x : UnitAddCircle)
      = tone (-fceo) (T * x) * pulseTrain g T fceo (T * x) := by
    rw [Function.Periodic.lift_coe]
    simp_rw [zsmul_one]
    exact periodisedEnvelope_apply fceo hT hc hb hg x
  rw [hP, smul_eq_mul, ← mul_assoc, fourier_neg_mul_tone hT.ne' fceo x n]

/-- **Step 1 applied to the train.** The pulse train is the sum of its comb lines with the
step-1 amplitudes, which by `lineCoeff_pulseTrain` are `f_rep ĝ(fₙ)`; summability comes from
`ĝ = O(|ν|^(-c))`, `c > 1`. -/
theorem pulseTrain_hasSum_lines {c : ℝ} (fceo : ℝ) (hT : 0 < T) (hc : Continuous g)
    (hb : 1 < b) (hg : g =O[cocompact ℝ] (|·| ^ (-b))) (hc1 : 1 < c)
    (hF : 𝓕 g =O[cocompact ℝ] (|·| ^ (-c))) (t : ℝ) :
    HasSum (fun n : ℤ => (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n)
        * tone (combLine (1 / T) fceo n) t) (pulseTrain g T fceo t) := by
  have hcoef : lineCoeff (pulseTrain g T fceo) T (2 * π * fceo * T)
      = fun n => (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n) :=
    funext (lineCoeff_pulseTrain fceo hT hc hb hg)
  have hs : Summable (lineCoeff (pulseTrain g T fceo) T (2 * π * fceo * T)) := by
    rw [hcoef]; exact (summable_fourier_combLine fceo hT hc1 hF).mul_left _
  have h := (pulseTrain_quasiPeriodic g T fceo).hasSum_lines hT
    (continuous_pulseTrain fceo hT hc hb hg) hs t
  rwa [hcoef, offsetFreq_two_pi_mul hT.ne' fceo] at h

/-- **Mean power of a pulse train (Parseval).** For a continuous pulse with
`g = O(|t|^(-b))`, `b > 1`, the line powers `|f_rep ĝ(fₙ)|²` add up to the mean power
`(1/T) ∫₀ᵀ |E|²`. No condition on `ĝ` is needed. -/
theorem pulseTrain_hasSum_norm_sq (fceo : ℝ) (hT : 0 < T) (hc : Continuous g) (hb : 1 < b)
    (hg : g =O[cocompact ℝ] (|·| ^ (-b))) :
    HasSum (fun n : ℤ => ‖(T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n)‖ ^ 2)
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖pulseTrain g T fceo t‖ ^ 2) := by
  have hcont := continuous_pulseTrain fceo hT hc hb hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hL2 : MemLp (pulseTrain g T fceo) 2 (volume.restrict (Set.Ioc 0 T)) :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht => hC t (Set.Ioc_subset_Icc_self ht)))
  have h := QuasiPeriodic.hasSum_lineCoeff_sq (Δφ := 2 * π * fceo * T) hT hL2
  simpa only [lineCoeff_pulseTrain fceo hT hc hb hg] using h

end Link2

end

end PhyslibQuantumOptics
