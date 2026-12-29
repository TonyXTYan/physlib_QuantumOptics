/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.TimingJitter
import PhyslibQuantumOptics.FrequencyComb.SampledCEO
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reading a carrier-envelope offset with bounded clock jitter

The two signed offset tones contribute equally to the timing error budget.
This budget depends on the coherent beat amplitude after filtering. It
vanishes if the matching teeth cancel.

* `jitteredCEO_error_le` compares the jittered complex readout with the
  noiseless uniform one, including arbitrary bounded additive errors.
* `jitteredCEO_cancel` shows that arbitrary timing errors cannot restore a
  beat cancelled in the filtered current.
* `jitteredCEO_alias` gives the exact effect of a constant delay when the
  two signs of the offset alias.
* `quadratureCurrent_delay_ne_zero` shows that even 1 ns of delay can undo
  exact cancellation at 40 million samples per second.
* `quadratureCurrent_jitter` separates 40 and 80 million samples per second
  with a threshold of one, allowing 1 ns of jitter and 0.1 of additive error.

As in `SampledCEO`, the two finite combs share a mode and polarisation.
The steady-state square-law detector rejects DC and frequencies above half
the repetition rate in magnitude. Gains at the two offsets are conjugate.
The nominal clock starts at zero. Only the current sees the timing errors.
The example uses frequencies in MHz and time in microseconds.
-/

namespace PhyslibQuantumOptics

open Complex ComplexConjugate Real

noncomputable section

variable {N : ℕ}

section Offset

variable {frep fceo : ℝ} {H : ℝ → ℂ}
    (hpos : 0 < fceo) (hhalf : 2 * fceo < frep)
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
    (hpair : H (-fceo) = conj (H fceo))

include hpos hhalf hband hzero hpair

/-- With DC and the upper bands removed, the entire current is the sum of
the two conjugate offset tones. Either both vanish or both are present. -/
theorem filteredDetector_eq_offsetPair (s u : Finset ℤ) (a b : ℤ → ℂ) :
    let z := H fceo * beatAmplitude (s ∩ u) a b
    filteredDetector H frep fceo s u a b =
      rfSignal {fceo, -fceo} (fun ν => if ν = fceo then z else conj z) := by
  funext t
  have he := ceo_weighted_sum hpos hhalf (W := fun d => tone d t)
    (tone_zero_freq t) hband s u a b
  have hm := congrArg (fun x : ℂ => x * tone fceo t) he
  have hn : -fceo ≠ fceo := by linarith
  have hi : fceo ∉ ({-fceo} : Finset ℝ) := by simp [hn.symm]
  simp only [hzero, zero_mul, add_zero, hpair, ← map_mul, Finset.sum_mul, add_mul,
    mul_assoc, ← tone_add_freq, sub_add_cancel, show -2 * fceo + fceo = -fceo by ring] at hm
  simp only [filteredDetector, rfSignal, Finset.sum_insert hi, Finset.sum_singleton, hn,
    ↓reduceIte, mul_assoc]
  exact hm

/-- The timing contribution is at most twice the angular frequency of
the offset times the timing budget and the magnitude of its coefficient. -/
theorem jitteredCEO_error_le (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
    {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
    let E := filteredDetector H frep fceo s u a b
    ‖jitteredRF N Δ fceo E δ e - sampledRF N Δ fceo E 0‖ ≤
      ε + 4 * π * J * fceo * ‖H fceo * beatAmplitude (s ∩ u) a b‖ := by
  dsimp only
  rw [filteredDetector_eq_offsetPair hpos hhalf hband hzero hpair]
  refine (jitteredRF_error_le hN Δ fceo _ _ hδ he).trans_eq ?_
  have hn : -fceo ≠ fceo := by linarith
  have hi : fceo ∉ ({-fceo} : Finset ℝ) := by simp [hn.symm]
  simp only [Finset.sum_insert hi, Finset.sum_singleton, hn, ↓reduceIte, abs_neg,
    abs_of_pos hpos, norm_conj]
  ring

/-- A vanishing filtered coefficient leaves just the additive error readout.
This holds for arbitrary time errors, even beyond the small-jitter regime. -/
theorem jitteredCEO_cancel (N : ℕ) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
    (hcancel : H fceo * beatAmplitude (s ∩ u) a b = 0) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
    jitteredRF N Δ fceo (filteredDetector H frep fceo s u a b) δ e =
      sampledRF N Δ fceo 0 e := by
  rw [filteredDetector_eq_offsetPair hpos hhalf hband hzero hpair]
  simp [jitteredRF, sampledRF, rfSignal, hcancel]

/-- A common sample delay rotates the coefficient before aliasing. Only
the real part of the rotated coefficient survives, doubled. -/
theorem jitteredCEO_alias (hN : 0 < N) {Δ : ℝ}
    (halias : ∃ k : ℤ, 2 * fceo * Δ = k) (s u : Finset ℤ) (a b : ℤ → ℂ) (d : ℝ) :
    let z := H fceo * beatAmplitude (s ∩ u) a b
    jitteredRF N Δ fceo (filteredDetector H frep fceo s u a b) (fun _ => d) 0 =
      ↑(2 * (z * tone fceo d).re) := by
  have hn : -fceo ≠ fceo := by linarith
  have hi : fceo ∉ ({-fceo} : Finset ℝ) := by simp [hn.symm]
  have hz : sampleResponse N 0 = 1 := sampleResponse_int hN ⟨0, by simp⟩
  dsimp only
  rw [filteredDetector_eq_offsetPair hpos hhalf hband hzero hpair, jitteredRF_const]
  simp only [Finset.sum_insert hi, Finset.sum_singleton, hn, ↓reduceIte, sub_self,
    zero_mul, hz, show fceo - -fceo = 2 * fceo by ring, sampleResponse_int hN halias,
    mul_one, ← conj_tone, ← map_mul, Complex.add_conj]

end Offset

/-- At the alias rate a constant delay produces exactly the same
demodulated quadrature sample on every clock tick. -/
theorem quadratureCurrent_delay (hN : 0 < N) (d : ℝ) :
    jitteredRF N (1 / 40) 20 quadratureCurrent (fun _ => d) 0 =
      ↑(-4 * Real.sin (2 * π * 20 * d)) := by
  rw [quadratureCurrent, jitteredCEO_alias (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (by norm_num [rfBand])
    hN ⟨1, by norm_num⟩]
  have ht : (tone 20 d).im = Real.sin (2 * π * 20 * d) := Complex.exp_ofReal_mul_I_im _
  norm_num [rfBand, beatAmplitude, Complex.mul_re, Complex.mul_im, ht]
  ring

/-- At 40 million samples per second, delaying every sample by 1 ns
makes the noiseless quadrature readout nonzero for every nonempty record. -/
theorem quadratureCurrent_delay_ne_zero (hN : 0 < N) :
    jitteredRF N (1 / 40) 20 quadratureCurrent (fun _ => 1 / 1000) 0 ≠ 0 := by
  rw [quadratureCurrent_delay hN]
  have hp := Real.sin_pos_of_pos_of_lt_pi
    (by positivity : 0 < 2 * π * 20 * (1 / 1000)) (by linarith [Real.pi_pos])
  exact_mod_cast mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) hp.ne'

/-- In microseconds, 1 ns is 0.001. Each of the two signed 20 MHz
lines has magnitude two, so the total error budget is 0.1 + 0.16π. -/
theorem quadratureCurrent_jitter_le (hN : 0 < N) (Δ : ℝ) {δ : ℕ → ℝ} {e : ℕ → ℂ}
    (hδ : ∀ m < N, |δ m| ≤ 1 / 1000) (he : ∀ m < N, ‖e m‖ ≤ 1 / 10) :
    ‖jitteredRF N Δ 20 quadratureCurrent δ e - sampledRF N Δ 20 quadratureCurrent 0‖ ≤
      0.1 + 0.16 * π := by
  unfold quadratureCurrent
  refine (jitteredCEO_error_le (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (by norm_num [rfBand])
    hN Δ _ _ _ _ hδ he).trans_eq ?_
  norm_num [rfBand, beatAmplitude, norm_mul]
  ring

/-- With a positive even sample count, the two rates remain on opposite
sides of threshold one. Their timing and additive errors may differ. -/
theorem quadratureCurrent_jitter (hN : 0 < N) {δ₁ δ₂ : ℕ → ℝ} {e₁ e₂ : ℕ → ℂ}
    (hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000) (hδ₂ : ∀ m < 2 * N, |δ₂ m| ≤ 1 / 1000)
    (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
    ‖jitteredRF (2 * N) (1 / 40) 20 quadratureCurrent δ₁ e₁‖ < 0.61 ∧
    1.39 < ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ₂ e₂‖ := by
  have hn : 0 < 2 * N := by positivity
  have h₁ := quadratureCurrent_jitter_le hn (1 / 40) hδ₁ he₁
  have h₂ := quadratureCurrent_jitter_le hn (1 / 80) hδ₂ he₂
  rw [quadratureCurrent_alias hn, sub_zero] at h₁
  rw [quadratureCurrent_recovered hN, norm_sub_rev] at h₂
  have hl := (norm_sub_norm_le _ _).trans h₂
  norm_num [norm_mul] at hl
  exact ⟨by linarith only [h₁, Real.pi_lt_d2], by linarith only [hl, Real.pi_lt_d2]⟩

end

end PhyslibQuantumOptics
