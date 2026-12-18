import PhyslibQuantumOptics.FrequencyComb.Lines
import Mathlib.Analysis.Fourier.PoissonSummation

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
* The sampled spectrum is summable: `Summable (n ↦ ĝ(fₙ))`. This is a hypothesis on the pulse;
  it holds e.g. when `ĝ` also decays like `|ν|^(-b)`, `b > 1` (any Schwartz pulse).

## Results

* `pulseTrain_quasiPeriodic`: the train is quasi-periodic with phase step `2π f_ceo T`
  (no hypotheses on `g`).
* `fourier_scaledEnvelope`: the Fourier transform of the rescaled, offset-free pulse.
* `pulseTrain_eq_tsum_lines`: the line expansion above.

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
  -- continuity and decay of the rescaled envelope
  have hHc : Continuous (scaledEnvelope g T fceo) :=
    ((continuous_tone _).comp (continuous_const.mul continuous_id)).mul
      (hc.comp (continuous_const.mul continuous_id))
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
  have hH : scaledEnvelope g T fceo =O[cocompact ℝ] (|·| ^ (-b)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      simp [scaledEnvelope])).trans hgT
  have hFH : (fun n : ℤ => 𝓕 (scaledEnvelope g T fceo) n)
      = fun n : ℤ => (T : ℂ)⁻¹ * 𝓕 g (combLine (1 / T) fceo n) :=
    funext fun n => fourier_scaledEnvelope g hT fceo n
  have hHs : Summable fun n : ℤ => 𝓕 (scaledEnvelope g T fceo) n := by
    rw [hFH]; exact hs.mul_left _
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hHc hb hH hHs (t / T)
  -- left side: the periodised envelope is `exp(-2π i f_ceo t)` times the pulse train
  have hL : ∑' n : ℤ, scaledEnvelope g T fceo (t / T + n)
      = tone (-fceo) t * pulseTrain g T fceo t := by
    rw [pulseTrain, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    congr 1
    funext n
    simp only [Equiv.neg_apply, scaledEnvelope]
    push_cast
    have hT0 : T ≠ 0 := hT.ne'
    rw [show T * (t / T + -(n : ℝ)) = t + -(n * T) by field_simp, tone_add_time,
      tone_neg_freq fceo (-(n * T)), neg_neg, ← sub_eq_add_neg]
    ring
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

end

end PhyslibQuantumOptics
