/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.JitteredCEO

/-!
# Sharp timing margins for a beat in quadrature

At 40 million samples per second every nominal sample lands on a zero of
the 20 MHz quadrature current. At 80 million samples per second the odd
samples land on extrema. Their contribution in the imaginary direction
changes only to second order in the timing error.

* `quadratureCurrent_slow_le` and `quadratureCurrent_fast_ge` bound the two
  magnitudes using sine and cosine of the largest phase error.
* `quadratureCurrent_slow_attains` and `quadratureCurrent_fast_attains` give
  records attaining those bounds with coherent additive errors.
* `quadratureCurrent_threshold_iff` characterises the exact interval of
  strict separating thresholds.
* `quadratureCurrent_threshold` certifies a range of thresholds at 1 ns jitter.

The clock and optical conventions are those of `JitteredCEO`. The nominal
grid begins at time zero. Timing errors can vary between samples and are
given in microseconds. The sharp bounds cover up to a quarter of a beat
period. The fast record has an even number of samples.
-/

namespace PhyslibQuantumOptics

open Complex ComplexConjugate Real

noncomputable section

variable {N : ℕ}

private theorem mixed (t d : ℝ) :
    quadratureCurrent (t + d) * tone (-20) t =
      2 * I * (tone 20 d - tone (-40) t * conj (tone 20 d)) := by
  rw [quadratureCurrent, filteredDetector_eq_offsetPair (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (by norm_num [rfBand])]
  norm_num [rfSignal, rfBand, beatAmplitude]
  have h₁ : tone 20 t * tone (-20) t = 1 := by
    rw [← tone_add_freq, add_neg_cancel, tone_zero_freq]
  have h₂ : tone (-20) t * tone (-20) t = tone (-40) t := by
    rw [← tone_add_freq]; norm_num
  simp only [map_ofNat]
  rw [tone_add_time, tone_add_time, conj_tone]
  linear_combination 2 * I * tone 20 d * h₁ - 2 * I * tone (-20) d * h₂

private theorem slow_phase (m : ℕ) : tone (-40) (m * (1 / 40)) = 1 := by
  have h : tone (-40) (m * (1 / 40)) = tone (-1) m := by
    unfold tone
    congr 1
    push_cast
    ring
  rw [h, tone_natCast, tone_one_eq_one_iff.mpr ⟨-1, by norm_num⟩, one_pow]

private theorem slow_sample (m : ℕ) (d : ℝ) :
    quadratureCurrent (m * (1 / 40) + d) * tone (-20) (m * (1 / 40)) =
      ↑(-4 * Real.sin (2 * π * 20 * d)) := by
  rw [mixed, slow_phase, one_mul, Complex.sub_conj,
    show (tone 20 d).im = Real.sin (2 * π * 20 * d) from Complex.exp_ofReal_mul_I_im _]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem odd_sample (m : ℕ) (d : ℝ) :
    quadratureCurrent ((↑(2 * m + 1 : ℕ)) * (1 / 80) + d) *
        tone (-20) (↑(2 * m + 1 : ℕ) * (1 / 80)) =
      ↑(4 * Real.cos (2 * π * 20 * d)) * I := by
  have h : tone (-40) (1 / 80) = -1 := by
    rw [tone, show 2 * π * (-40) * (1 / 80) = -π by ring, ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [mixed, show (↑(2 * m + 1 : ℕ) * (1 / 80) : ℝ) = m * (1 / 40) + 1 / 80 by
        push_cast; ring, tone_add_time, slow_phase, one_mul, h, neg_one_mul, sub_neg_eq_add,
      Complex.add_conj,
      show (tone 20 d).re = Real.cos (2 * π * 20 * d) from Complex.exp_ofReal_mul_I_re _]
  push_cast
  ring

/-- At 80 million samples per second each successive pair of clock ticks
gives one real contribution and one imaginary contribution. -/
theorem quadratureCurrent_fast_eq (N : ℕ) (δ : ℕ → ℝ) :
    jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ 0 =
      (∑ m ∈ Finset.range N, (↑(-4 * Real.sin (2 * π * 20 * δ (2 * m))) +
        ↑(4 * Real.cos (2 * π * 20 * δ (2 * m + 1))) * I)) / (↑(2 * N : ℕ) : ℂ) := by
  simp only [jitteredRF, Pi.zero_apply, add_zero]
  congr 1
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show (↑(2 * n : ℕ) * (1 / 80) : ℝ) = n * (1 / 40) by push_cast; ring,
      slow_sample, odd_sample, add_assoc]

private theorem phase_bound {d J : ℝ} (hd : |d| ≤ J) :
    |2 * π * 20 * d| ≤ 2 * π * 20 * J := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * 20)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem quarter_beat {J : ℝ} (hJ : J ≤ 1 / 80) :
    2 * π * 20 * J ≤ π / 2 := by
  linarith only [mul_le_mul_of_nonneg_left hJ Real.pi_pos.le]

/-- At the slower clock the phase error can put every readout sample
on the same side of the zero. The timing allowance is at most 12.5 ns. -/
theorem quadratureCurrent_slow_le (hN : 0 < N) {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ}
    (hJ : J ≤ 1 / 80) (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
    ‖jitteredRF N (1 / 40) 20 quadratureCurrent δ e‖ ≤
      4 * Real.sin (2 * π * 20 * J) + ε := by
  have h := (norm_sub_norm_le _ _).trans
    (jitteredRF_noise_le hN (1 / 40) 20 quadratureCurrent δ he)
  suffices hs : ‖jitteredRF N (1 / 40) 20 quadratureCurrent δ 0‖ ≤
      4 * Real.sin (2 * π * 20 * J) by linarith
  simp only [jitteredRF, Pi.zero_apply, add_zero, slow_sample, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _m ∈ Finset.range N, 4 * Real.sin (2 * π * 20 * J) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm' := phase_bound (hδ m (Finset.mem_range.mp hm))
      rw [norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (hm'.trans ((quarter_beat hJ).trans (by
          linarith [Real.pi_pos])))]
      exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by exact le_trans (by linarith [Real.pi_pos]) (abs_nonneg _)) (quarter_beat hJ) hm')
        (by norm_num)
    _ = _ := by simp [mul_comm]

/-- At the faster clock the odd ticks alone guarantee this magnitude.
The jitter on the even ticks need not be bounded. -/
theorem quadratureCurrent_fast_ge (hN : 0 < N) {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ}
    (hJ : J ≤ 1 / 80) (hδ : ∀ m < N, |δ (2 * m + 1)| ≤ J)
    (he : ∀ m < 2 * N, ‖e m‖ ≤ ε) :
    2 * Real.cos (2 * π * 20 * J) - ε ≤
      ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ e‖ := by
  have h := jitteredRF_noise_le (by positivity : 0 < 2 * N) (1 / 80) 20 quadratureCurrent δ he
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  suffices hs : 2 * Real.cos (2 * π * 20 * J) ≤
      ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ 0‖ by linarith
  rw [quadratureCurrent_fast_eq, norm_div, Complex.norm_natCast, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
  rw [← Complex.imCLM_apply, map_sum]
  calc
    _ = ∑ _m ∈ Finset.range N, 4 * Real.cos (2 * π * 20 * J) := by
      simp
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Complex.imCLM_apply, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      have hm' := phase_bound (hδ m (Finset.mem_range.mp hm))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Real.cos_abs (2 * π * 20 * δ (2 * m + 1))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        ((quarter_beat hJ).trans (by linarith [Real.pi_pos])) hm'

/-- A common delay and a coherent negative error attain the slower
clock's upper bound. -/
theorem quadratureCurrent_slow_attains (hN : 0 < N) {J ε : ℝ}
    (hJ₀ : 0 ≤ J) (hJ : J ≤ 1 / 80) (hε : 0 ≤ ε) :
    ∃ (δ : ℕ → ℝ) (e : ℕ → ℂ), (∀ m, |δ m| ≤ J) ∧ (∀ m, ‖e m‖ ≤ ε) ∧
      ‖jitteredRF N (1 / 40) 20 quadratureCurrent δ e‖ =
        4 * Real.sin (2 * π * 20 * J) + ε := by
  refine ⟨fun _ => J, fun m => -↑ε * tone 20 (m * (1 / 40)), fun _ => (abs_of_nonneg hJ₀).le,
    fun _ => by simp [abs_of_nonneg hε], ?_⟩
  rw [jitteredRF_coherent_error hN, quadratureCurrent_delay hN, ← ofReal_neg, ← ofReal_add,
    norm_real, Real.norm_eq_abs]
  have hs : 0 ≤ Real.sin (2 * π * 20 * J) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((quarter_beat hJ).trans (by linarith [Real.pi_pos]))
  rw [abs_of_nonpos (by linarith)]
  ring

/-- Delay just the odd ticks and choose the coherent error opposite
to the imaginary readout. This attains the faster clock's lower bound
whenever the bound is nonnegative. -/
theorem quadratureCurrent_fast_attains (hN : 0 < N) {J ε : ℝ}
    (hJ₀ : 0 ≤ J) (hε : 0 ≤ ε) (hpos : ε ≤ 2 * Real.cos (2 * π * 20 * J)) :
    ∃ (δ : ℕ → ℝ) (e : ℕ → ℂ), (∀ m, |δ m| ≤ J) ∧ (∀ m, ‖e m‖ ≤ ε) ∧
      ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ e‖ =
        2 * Real.cos (2 * π * 20 * J) - ε := by
  let δ (m : ℕ) := if Even m then 0 else J
  refine ⟨δ, fun m => -↑ε * I * tone 20 (m * (1 / 80)), fun m => ?_,
    fun _ => by simp [abs_of_nonneg hε], ?_⟩
  · unfold δ
    split <;> simp [hJ₀, abs_of_nonneg hJ₀]
  have h : jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ 0 =
      ↑(2 * Real.cos (2 * π * 20 * J)) * I := by
    rw [quadratureCurrent_fast_eq]
    simp [δ]
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hn]
    ring
  rw [jitteredRF_coherent_error (by positivity : 0 < 2 * N), h, ← add_mul, ← ofReal_neg,
    ← ofReal_add, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
    ← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr hpos)]

/-- Exact criterion for strict separation by a fixed threshold. The errors
at the two rates need not be the same. The additive budget is assumed
small enough that the lower magnitude bound is nonnegative. -/
theorem quadratureCurrent_threshold_iff (hN : 0 < N) {J ε : ℝ} (τ : ℝ)
    (hJ₀ : 0 ≤ J) (hJ : J ≤ 1 / 80) (hε : 0 ≤ ε)
    (hpos : ε ≤ 2 * Real.cos (2 * π * 20 * J)) :
    (∀ δ₁ δ₂ : ℕ → ℝ, ∀ e₁ e₂ : ℕ → ℂ,
      (∀ m < 2 * N, |δ₁ m| ≤ J) → (∀ m < 2 * N, |δ₂ m| ≤ J) →
      (∀ m < 2 * N, ‖e₁ m‖ ≤ ε) → (∀ m < 2 * N, ‖e₂ m‖ ≤ ε) →
      ‖jitteredRF (2 * N) (1 / 40) 20 quadratureCurrent δ₁ e₁‖ < τ ∧
      τ < ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ₂ e₂‖) ↔
      4 * Real.sin (2 * π * 20 * J) + ε < τ ∧ τ < 2 * Real.cos (2 * π * 20 * J) - ε := by
  have hn : 0 < 2 * N := by positivity
  constructor
  · intro h
    obtain ⟨δ₁, e₁, hd₁, he₁, hs⟩ := quadratureCurrent_slow_attains hn hJ₀ hJ hε
    obtain ⟨δ₂, e₂, hd₂, he₂, hf⟩ := quadratureCurrent_fast_attains hN hJ₀ hε hpos
    rw [← hs, ← hf]
    exact h δ₁ δ₂ e₁ e₂ (fun m _ => hd₁ m) (fun m _ => hd₂ m)
      (fun m _ => he₁ m) (fun m _ => he₂ m)
  · rintro ⟨hs, hf⟩ δ₁ δ₂ e₁ e₂ hd₁ hd₂ he₁ he₂
    exact ⟨(quadratureCurrent_slow_le hn hJ hd₁ he₁).trans_lt hs,
      hf.trans_le (quadratureCurrent_fast_ge hN hJ (fun m hm => hd₂ (2 * m + 1) (by omega)) he₂)⟩

/-- Every threshold from 0.61 to 1.88, including one, separates the two
sample rates under the stated 1 ns and 0.1 bounds. At the fast rate only
the odd ticks need timing control. -/
theorem quadratureCurrent_threshold (hN : 0 < N) {τ : ℝ} (hτ : τ ∈ Set.Icc 0.61 1.88)
    {δ₁ δ₂ : ℕ → ℝ} {e₁ e₂ : ℕ → ℂ}
    (hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000)
    (hδ₂ : ∀ m < N, |δ₂ (2 * m + 1)| ≤ 1 / 1000)
    (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
    ‖jitteredRF (2 * N) (1 / 40) 20 quadratureCurrent δ₁ e₁‖ < τ ∧
    τ < ‖jitteredRF (2 * N) (1 / 80) 20 quadratureCurrent δ₂ e₂‖ := by
  have h₁ := quadratureCurrent_jitter_le (by positivity : 0 < 2 * N) (1 / 40) hδ₁ he₁
  rw [quadratureCurrent_alias (by positivity), sub_zero] at h₁
  have h₂ := quadratureCurrent_fast_ge hN (by norm_num) hδ₂ he₂
  have hp : 2 * π * 20 * (1 / 1000) < 0.1261 := by linarith only [Real.pi_lt_d2]
  have hl : 1.88 < 2 * Real.cos (2 * π * 20 * (1 / 1000)) - 1 / 10 := by
    have hs := pow_lt_pow_left₀ hp (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    linarith only [hs, Real.one_sub_sq_div_two_le_cos (x := 2 * π * 20 * (1 / 1000))]
  exact ⟨by linarith only [h₁, Real.pi_lt_d2, hτ.1], hτ.2.trans_lt (hl.trans_le h₂)⟩

end

end PhyslibQuantumOptics
