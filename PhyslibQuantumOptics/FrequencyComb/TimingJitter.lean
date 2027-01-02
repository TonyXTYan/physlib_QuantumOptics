/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Sampling

/-!
# Sampling-clock jitter with a reference on the nominal grid

A sampler reads the current at time `m Δ + δ m`. The digital mixer still
uses `m Δ`, starting from phase zero. Each tone therefore picks up a phase
error proportional to its own signed frequency. Mixing at the actual sample
time would give a different phase error.

* `jitteredRF_zero` recovers uniform sampling with additive errors.
* `jitteredRF_error_le` bounds the complex error for any finite signed spectrum.
* `jitteredDetector_error_le` uses the filtered, coherently summed coefficients
  of the f–2f current. A cancelled line contributes zero to the bound.
* `jitteredRF_const` gives the exact effect of a common delay.

Frequencies are in cycles per unit time. The record is nonempty for the
error estimates. Clock errors and additive sample errors may vary arbitrarily
within their bounds, including correlated errors and deterministic offsets.
-/

namespace PhyslibQuantumOptics

open Complex Real

noncomputable section

/-- The digital reference runs at the nominal times. Only the current is
sampled at the displaced times, with additive error before mixing. -/
def jitteredRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.range N, (E (m * Δ + δ m) + e m) * tone (-f) (m * Δ)) / (N : ℂ)

/-- Zero clock error leaves precisely the uniform readout. -/
@[simp] theorem jitteredRF_zero (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (e : ℕ → ℂ) :
    jitteredRF N Δ f E 0 e = sampledRF N Δ f E e := by
  simp [jitteredRF, sampledRF]

/-- A zero jitter budget need only hold on the recorded samples. The same
uniform additive error estimate then applies to an arbitrary current. -/
theorem jitteredRF_zero_budget {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ)
    {δ : ℕ → ℝ} {e : ℕ → ℂ} {ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ 0) (he : ∀ m < N, ‖e m‖ ≤ ε) :
    ‖jitteredRF N Δ f E δ e - sampledRF N Δ f E 0‖ ≤ ε := by
  have h : jitteredRF N Δ f E δ e = sampledRF N Δ f E e := by
    unfold jitteredRF sampledRF
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [abs_nonpos_iff.mp (hδ m (Finset.mem_range.mp hm)), add_zero]
  rw [h]
  exact sampledRF_noise_le hN Δ f E he

/-- One tone moves by at most its angular frequency times the timing error. -/
theorem norm_tone_shift_le (ν t d : ℝ) :
    ‖tone ν (t + d) - tone ν t‖ ≤ 2 * π * |ν| * |d| := by
  rw [tone_add_time, ← mul_sub_one, norm_mul, norm_tone, one_mul,
    tone, mul_comm _ I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]

/-- For a finite spectrum the effect of a common time shift depends on
the first absolute frequency moment of the complex amplitudes. -/
theorem norm_rfSignal_shift_le (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) {d J : ℝ}
    (hd : |d| ≤ J) :
    ‖rfSignal S c (t + d) - rfSignal S c t‖ ≤ 2 * π * J * ∑ ν ∈ S, |ν| * ‖c ν‖ := by
  rw [rfSignal, rfSignal, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ ‖c ν‖ * (2 * π * |ν| * J) := by
      gcongr
      exact (norm_tone_shift_le ν t d).trans (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by ring

/-- Sampling jitter acts as an extra additive error when the mixer uses
the nominal clock. -/
theorem jitteredRF_eq_sampledRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
    jitteredRF N Δ f E δ e =
      sampledRF N Δ f E (fun m => e m + (E (m * Δ + δ m) - E (m * Δ))) := by
  unfold jitteredRF sampledRF
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- At fixed clock errors the change from additive sample noise is
exactly the nominal readout of the noise on its own. -/
theorem jitteredRF_add_noise (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
    jitteredRF N Δ f E δ e = jitteredRF N Δ f E δ 0 + sampledRF N Δ f 0 e := by
  simp [jitteredRF, sampledRF, add_mul, Finset.sum_add_distrib, add_div]

/-- The additive bound still holds when both records share the same
timing errors, however large those errors are. -/
theorem jitteredRF_noise_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ)
    {e : ℕ → ℂ} {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
    ‖jitteredRF N Δ f E δ e - jitteredRF N Δ f E δ 0‖ ≤ ε := by
  rw [jitteredRF_add_noise, add_sub_cancel_left]
  simpa [sampledRF] using sampledRF_noise_le hN Δ f 0 he

/-- A coherent error at the nominal reference frequency changes the readout
by its full complex amplitude even if the sampling times are irregular. -/
theorem jitteredRF_coherent_error {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ)
    (δ : ℕ → ℝ) (z : ℂ) :
    jitteredRF N Δ f E δ (fun m => z * tone f (m * Δ)) = jitteredRF N Δ f E δ 0 + z := by
  rw [jitteredRF_add_noise, sampledRF_coherent_error hN]
  simp [sampledRF]

/-- The change from the noiseless uniform readout is at most the additive
error budget plus the time budget times a bound on the slope of the signal. -/
theorem jitteredRF_error_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ)
    {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
    ‖jitteredRF N Δ f (rfSignal S c) δ e - sampledRF N Δ f (rfSignal S c) 0‖ ≤
      ε + 2 * π * J * ∑ ν ∈ S, |ν| * ‖c ν‖ := by
  rw [jitteredRF_eq_sampledRF]
  apply sampledRF_noise_le hN
  intro m hm
  exact (norm_add_le _ _).trans
    (add_le_add (he m hm) (norm_rfSignal_shift_le S c _ (hδ m hm)))

/-- For the filtered comb current the gain acts on the coherent coefficient
at each signed frequency. This estimate allows arbitrary steady-state gains. -/
theorem jitteredDetector_error_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ)
    (H : ℝ → ℂ) (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
    {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
    let E := filteredDetector H frep fceo s u a b
    ‖jitteredRF N Δ f E δ e - sampledRF N Δ f E 0‖ ≤
      ε + 2 * π * J * ∑ ν ∈ detectorRFSet frep fceo s u,
        |ν| * ‖H ν * detectorRFCoeff frep fceo s u a b ν‖ :=
  jitteredRF_error_le hN Δ f _ _ hδ he

/-- A constant timing error rotates each spectral coefficient before
the usual Dirichlet response is applied. -/
theorem jitteredRF_const (N : ℕ) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) (d : ℝ) :
    jitteredRF N Δ f (rfSignal S c) (fun _ => d) 0 =
      ∑ ν ∈ S, c ν * tone ν d * sampleResponse N ((f - ν) * Δ) := by
  rw [← sampledRF_eq_sum N Δ f S (fun ν => c ν * tone ν d)]
  simp only [jitteredRF, sampledRF, rfSignal, tone_add_time, mul_assoc,
    mul_comm (tone _ d)]

end

end PhyslibQuantumOptics
