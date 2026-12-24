/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Comb
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Comb lines from a pulse train (Fourier series)

A mode-locked pulse train repeats every `T = 1/f_rep` up to a carrier-envelope phase step `Δφ`:
`E (t + T) = exp(i Δφ) E t` (`QuasiPeriodic E T Δφ`). Removing the offset tone
`exp(2π i f_ceo t)` with `f_ceo = Δφ / (2π T)` leaves a `T`-periodic function, whose Fourier
series is the comb: `E t = ∑ₙ cₙ exp(2π i fₙ t)`, `fₙ = n f_rep + f_ceo`.

## Model (assumptions, all explicit)

* `QuasiPeriodic E T Δφ` with `0 < T`.
* For the pointwise line expansion: `E` continuous and the line amplitudes `cₙ` summable
  (`Summable (lineCoeff E T Δφ)`). This is a hypothesis on the pulse, not a consequence of
  quasi-periodicity; it holds e.g. for smooth pulses.
* For Parseval: only finite energy per period, `MemLp E 2` on `(0, T]`.

## Results

* `lineCoeff_eq_fourierCoeffOn`: the line amplitude `cₙ = (1/T) ∫₀ᵀ exp(-2π i fₙ t) E t dt` is
  the `n`-th Fourier coefficient of the offset-free envelope.
* `QuasiPeriodic.hasSum_lines`: `E t = ∑ₙ cₙ exp(2π i fₙ t)` for every `t`, with
  `fₙ = combLine (1/T) f_ceo n`.
* `QuasiPeriodic.hasSum_lineCoeff_sq` (Parseval): `∑ₙ |cₙ|² = (1/T) ∫₀ᵀ |E|²`, the mean power
  is the sum of the line powers.

All results are fully proved (no `sorry`, no extra axioms).
-/

namespace PhyslibQuantumOptics

open Complex Real MeasureTheory

noncomputable section

/-- Offset frequency of a train with period `T` and phase step `Δφ`: `f_ceo = Δφ / (2π T)`. -/
def offsetFreq (T Δφ : ℝ) : ℝ := Δφ / (2 * π * T)

/-- Amplitude of comb line `n`: `cₙ = (1/T) ∫₀ᵀ exp(-2π i fₙ t) E t dt` with
`fₙ = n/T + f_ceo`. -/
def lineCoeff (E : ℝ → ℂ) (T Δφ : ℝ) (n : ℤ) : ℂ :=
  (1 / T : ℝ) • ∫ t in (0 : ℝ)..T, tone (-combLine (1 / T) (offsetFreq T Δφ) n) t * E t

lemma continuous_tone (f : ℝ) : Continuous (tone f) := by
  unfold tone; fun_prop

/-- The line frequency splits as `exp(2π i fₙ t) = exp(2π i f_ceo t) · exp(2π i n t / T)`. -/
lemma tone_combLine_eq (T fceo t : ℝ) (n : ℤ) :
    tone (combLine (1 / T) fceo n) t
      = tone fceo t * Complex.exp (2 * π * Complex.I * n * t / T) := by
  simp only [tone, combLine, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `exp(-2π i fₙ t) = exp(2π i (-n) t / T) · exp(-2π i f_ceo t)`. -/
lemma tone_neg_combLine (T fceo t : ℝ) (n : ℤ) :
    tone (-combLine (1 / T) fceo n) t
      = Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * t / T) * tone (-fceo) t := by
  simp only [tone, combLine, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `cₙ` is the `n`-th Fourier coefficient on `(0, T]` of `exp(-2π i f_ceo t) E t`. -/
lemma lineCoeff_eq_fourierCoeffOn (E : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (Δφ : ℝ) (n : ℤ) :
    lineCoeff E T Δφ n
      = fourierCoeffOn hT (fun t => tone (-offsetFreq T Δφ) t * E t) n := by
  rw [fourierCoeffOn_eq_integral]
  simp_rw [fourier_coe_apply]
  simp only [sub_zero, lineCoeff]
  refine congrArg ((1 / T : ℝ) • ·) (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [smul_eq_mul, ← mul_assoc, tone_neg_combLine]

namespace QuasiPeriodic

variable {E : ℝ → ℂ} {T Δφ : ℝ}

/-- The offset-free envelope `exp(-2π i f_ceo t) E t` as a continuous function on `ℝ/Tℤ`. -/
def envelope (hE : QuasiPeriodic E T Δφ) (hT : T ≠ 0) (hc : Continuous E) :
    C(AddCircle T, ℂ) :=
  ⟨(hE.mul_tone_periodic hT).lift,
    continuous_coinduced_dom.mpr ((continuous_tone _).mul hc)⟩

@[simp] lemma envelope_coe (hE : QuasiPeriodic E T Δφ) (hT : T ≠ 0) (hc : Continuous E)
    (t : ℝ) : hE.envelope hT hc (t : AddCircle T) = tone (-offsetFreq T Δφ) t * E t :=
  rfl

lemma fourierCoeff_envelope [hT : Fact (0 < T)] (hE : QuasiPeriodic E T Δφ)
    (hc : Continuous E) (n : ℤ) :
    fourierCoeff (hE.envelope hT.out.ne' hc) n = lineCoeff E T Δφ n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, lineCoeff]
  refine congrArg ((1 / T : ℝ) • ·) (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [smul_eq_mul, envelope_coe, fourier_coe_apply, tone_neg_combLine, ← mul_assoc]

/-- **Comb lines.** A continuous pulse train with summable line amplitudes is the sum of its
comb lines: `E t = ∑ₙ cₙ exp(2π i (n f_rep + f_ceo) t)`, `f_rep = 1/T`,
`f_ceo = Δφ / (2π T)`. -/
theorem hasSum_lines (hE : QuasiPeriodic E T Δφ) (hT : 0 < T) (hc : Continuous E)
    (hs : Summable (lineCoeff E T Δφ)) (t : ℝ) :
    HasSum (fun n : ℤ => lineCoeff E T Δφ n * tone (combLine (1 / T) (offsetFreq T Δφ) n) t)
      (E t) := by
  have := Fact.mk hT
  have hcoef : fourierCoeff (hE.envelope hT.ne' hc) = lineCoeff E T Δφ :=
    funext (hE.fourierCoeff_envelope hc)
  have h := has_pointwise_sum_fourier_series_of_summable (hcoef ▸ hs) (t : AddCircle T)
  rw [hcoef] at h
  have h2 := h.mul_left (tone (offsetFreq T Δφ) t)
  convert h2 using 1
  · funext n
    rw [smul_eq_mul, fourier_coe_apply, tone_combLine_eq]
    ring
  · rw [envelope_coe, ← mul_assoc, ← tone_add_freq, add_neg_cancel, tone_zero_freq, one_mul]

/-- **Parseval for a comb.** With finite energy per period, the line powers add up to the mean
power: `∑ₙ |cₙ|² = (1/T) ∫₀ᵀ |E t|² dt`. -/
theorem hasSum_lineCoeff_sq (hT : 0 < T)
    (hL2 : MemLp E 2 (volume.restrict (Set.Ioc 0 T))) :
    HasSum (fun n : ℤ => ‖lineCoeff E T Δφ n‖ ^ 2) (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖E t‖ ^ 2) := by
  have hL2' : MemLp (fun t => tone (-offsetFreq T Δφ) t * E t) 2
      (volume.restrict (Set.Ioc 0 T)) :=
    hL2.congr_norm ((continuous_tone _).aestronglyMeasurable.mul hL2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by simp)
  have h := hasSum_sq_fourierCoeffOn hT hL2'
  simp only [sub_zero, norm_mul, norm_tone, one_mul, smul_eq_mul] at h
  simpa only [lineCoeff_eq_fourierCoeffOn E hT] using h

end QuasiPeriodic

end

end PhyslibQuantumOptics
