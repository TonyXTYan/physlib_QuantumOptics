/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Sampling
import PhyslibQuantumOptics.FrequencyComb.Passband

/-!
# A sampled f–2f detector and the loss of a quadrature at the Nyquist rate

With DC and the upper bands rejected, conjugate gains at opposite offsets
give a real pair of tones. Let `z` denote the gain times the coherent sum
over matching teeth. On sampling, the negative tone can coincide with the
positive one, even if the analogue filter passed exactly the desired pair.

* `sampledCEO_ne_zero_iff` detects any nonzero `z` without noise once two
  samples are available, provided the two tones do not alias.
* `sampledCEO_alias` gives twice the real part of `z` in the alias case.
* `sampledCEO_error_le` includes leakage and arbitrary bounded sample errors.
* `quadratureCurrent_noisy` separates two sample rates in a worked example
  even with errors up to 0.1 per sample. The offset is 20 MHz. Sampling
  at 40 million samples per second can miss the entire beat, while sampling
  at twice that rate recovers it with any positive even sample count.

The offset is strictly between zero and half the repetition rate. The two
finite combs share a spatial mode and polarisation. The square-law detector
and the RF filter are in steady state. The filter rejects DC and all
frequencies above half the repetition rate in magnitude. Sampling is
uniform from time zero with exact clock and reference. Noise enters as
an additive sample error. No stochastic or timing model is assumed.
-/

namespace PhyslibQuantumOptics

open Complex ComplexConjugate

noncomputable section

variable {N : ℕ}

section Offset

variable {frep fceo : ℝ} {H : ℝ → ℂ}
    (hpos : 0 < fceo) (hhalf : 2 * fceo < frep)
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
    (hpair : H (-fceo) = conj (H fceo))

include hpos hhalf hband hzero hpair

/-- The negative tone is weighted by the normalised Dirichlet response
at twice the CEO in cycles per sample. -/
theorem sampledCEO_eq (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    let z := H fceo * beatAmplitude (s ∩ u) a b
    sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) 0 =
      z + conj z * sampleResponse N (2 * fceo * Δ) := by
  let W (d : ℝ) := sampleResponse N (-d * Δ)
  have hW : W 0 = 1 := sampleResponse_int hN ⟨0, by simp⟩
  have he := ceo_weighted_sum hpos hhalf hW hband s u a b
  simp only [W, neg_sub, hzero, zero_mul, add_zero, hpair, ← map_mul,
    show -(-2 * fceo) = 2 * fceo by ring] at he
  rw [filteredDetector, sampledRF_eq_sum]
  exact he

/-- With at least two samples and no alias between the two offset tones,
no nonzero signal disappears in the noiseless readout. -/
theorem sampledCEO_ne_zero_iff (hN : 2 ≤ N) {Δ : ℝ}
    (hsep : ¬ ∃ k : ℤ, 2 * fceo * Δ = k) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) 0 ≠ 0 ↔
      H fceo ≠ 0 ∧ beatAmplitude (s ∩ u) a b ≠ 0 := by
  rw [sampledCEO_eq hpos hhalf hband hzero hpair (by omega : 0 < N), ← mul_ne_zero_iff]
  generalize H fceo * beatAmplitude (s ∩ u) a b = z
  constructor
  · exact fun hr hz => hr (by simp [hz])
  · intro hz h
    have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, Complex.norm_conj] at he
    exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr hz)
      (norm_sampleResponse_lt_one hN hsep)).ne he.symm

/-- When the sampled offsets coincide, the imaginary part of the gained
coefficient is lost for every positive number of samples. -/
theorem sampledCEO_alias (hN : 0 < N) {Δ : ℝ}
    (halias : ∃ k : ℤ, 2 * fceo * Δ = k) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) 0 =
      ↑(2 * (H fceo * beatAmplitude (s ∩ u) a b).re) := by
  rw [sampledCEO_eq hpos hhalf hband hzero hpair hN, sampleResponse_int hN halias,
    mul_one, Complex.add_conj]

/-- When the difference between the two offset tones completes a whole
number of cycles over the record without aliasing, recovery is exact. -/
theorem sampledCEO_exact (hN : 0 < N) {Δ : ℝ}
    (hsep : ¬ ∃ k : ℤ, 2 * fceo * Δ = k) (hgrid : ∃ k : ℤ, N * (2 * fceo * Δ) = k)
    (s u : Finset ℤ) (a b : ℤ → ℂ) :
    sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) 0 =
      H fceo * beatAmplitude (s ∩ u) a b := by
  rw [sampledCEO_eq hpos hhalf hband hzero hpair hN, sampleResponse_zero hsep hgrid,
    mul_zero, add_zero]

/-- Worst-case readout error from arbitrary bounded sample noise and
leakage of the reflected line. No averaging benefit is assumed for noise. -/
theorem sampledCEO_error_le (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
    {e : ℕ → ℂ} {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
    let z := H fceo * beatAmplitude (s ∩ u) a b
    ‖sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) e - z‖ ≤
      ε + ‖z‖ * ‖sampleResponse N (2 * fceo * Δ)‖ := by
  have h := sampledRF_noise_le hN Δ fceo (filteredDetector H frep fceo s u a b) he
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ?_)
  rw [sampledCEO_eq hpos hhalf hband hzero hpair hN, add_sub_cancel_left, norm_mul, norm_conj]

/-- The remaining margin after reflected-tone leakage suffices to exceed
a threshold `τ` even with errors up to `ε` per sample. -/
theorem sampledCEO_gt (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
    {e : ℕ → ℂ} {ε τ : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε)
    (hmargin : τ + ε < ‖H fceo * beatAmplitude (s ∩ u) a b‖ *
      (1 - ‖sampleResponse N (2 * fceo * Δ)‖)) :
    τ < ‖sampledRF N Δ fceo (filteredDetector H frep fceo s u a b) e‖ := by
  have h := sampledCEO_error_le hpos hhalf hband hzero hpair hN Δ s u a b he
  dsimp only at h
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  linarith only [hmargin, h']

end Offset

/-- The two matched teeth contribute in phase quadrature with respect to
the reference. The true coefficient has magnitude two. -/
theorem two_tooth_quadrature :
    detectorRFCoeff 100 20 {0, 1} {0, 1} (fun _ => 1) (fun _ => I) 20 = 2 * I := by
  rw [detectorRFCoeff_at_ceo (by norm_num) (by norm_num)]
  norm_num [beatAmplitude]

/-- The two-tooth quadrature example with a 1–50 MHz passband. Frequencies
are in MHz and time in microseconds, so 1/40 is 25 ns. -/
def quadratureCurrent : ℝ → ℂ :=
  filteredDetector (rfBand 1 50) 100 20 {0, 1} {0, 1} (fun _ => 1) (fun _ => I)

/-- At 40 million samples per second the two signs of 20 MHz alias. A
nonzero beat in quadrature disappears for every nonempty record. -/
theorem quadratureCurrent_alias (hN : 0 < N) :
    sampledRF N (1 / 40) 20 quadratureCurrent 0 = 0 := by
  rw [quadratureCurrent, sampledCEO_alias (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (by norm_num [rfBand])
    hN ⟨1, by norm_num⟩]
  norm_num [rfBand, beatAmplitude]

/-- At 80 million samples per second every positive even sample count
recovers the complex beat exactly. -/
theorem quadratureCurrent_recovered (hN : 0 < N) :
    sampledRF (2 * N) (1 / 80) 20 quadratureCurrent 0 = 2 * I := by
  have hsep : ¬ ∃ k : ℤ, (2 * 20 * (1 / 80) : ℝ) = k := by
    rintro ⟨k, hk⟩
    have hk₀ : (0 : ℝ) < k := by linarith
    have hk₁ : (k : ℝ) < 1 := by linarith
    have : 0 < k := by exact_mod_cast hk₀
    have : k < 1 := by exact_mod_cast hk₁
    omega
  have hgrid : ∃ k : ℤ, ((2 * N : ℕ) : ℝ) * (2 * 20 * (1 / 80)) = k :=
    ⟨N, by push_cast; ring⟩
  rw [quadratureCurrent, sampledCEO_exact (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (by norm_num [rfBand])
    (by positivity) hsep hgrid]
  norm_num [rfBand, beatAmplitude]

/-- With errors up to 0.1 in the same units as the current, the two
readout magnitudes are separated by at least 1.8 for any positive even
number of samples. The errors at the two rates may differ. -/
theorem quadratureCurrent_noisy (hN : 0 < N) {e₁ e₂ : ℕ → ℂ}
    (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
    ‖sampledRF (2 * N) (1 / 40) 20 quadratureCurrent e₁‖ ≤ 1 / 10 ∧
    19 / 10 ≤ ‖sampledRF (2 * N) (1 / 80) 20 quadratureCurrent e₂‖ ∧
    ‖sampledRF (2 * N) (1 / 80) 20 quadratureCurrent e₂‖ ≤ 21 / 10 := by
  have hn : 0 < 2 * N := by positivity
  have h₁ := sampledRF_noise_le hn (1 / 40) 20 quadratureCurrent he₁
  have h₂ := sampledRF_noise_le hn (1 / 80) 20 quadratureCurrent he₂
  rw [quadratureCurrent_alias hn, sub_zero] at h₁
  rw [quadratureCurrent_recovered hN] at h₂
  have hu := (norm_sub_norm_le _ _).trans h₂
  rw [norm_sub_rev] at h₂
  have hl := (norm_sub_norm_le _ _).trans h₂
  norm_num [norm_mul] at hl hu
  exact ⟨h₁, by linarith only [hl], by linarith only [hu]⟩

end

end PhyslibQuantumOptics
