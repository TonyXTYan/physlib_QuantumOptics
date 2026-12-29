/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Window
import PhyslibQuantumOptics.FrequencyComb.FiniteTrain

/-!
# Uniform sampling of signed RF lines

A complex readout averages the samples after mixing with the conjugate
reference. Other lines contribute through the normalised Dirichlet
kernel. At integer cycles per sample the kernel is one, however many
samples we take. For two or more samples its magnitude is strictly less
than one at every other frequency difference.

* `sampledRF_eq_sum` computes the noiseless readout for any finite spectrum.
* `sampledRF_eq_alias_sum` groups exactly the indistinguishable lines
  when the differences complete whole cycles over the record.
* `sampledRF_noise_le` bounds the error from arbitrary bounded sample noise.

The first sample is at time zero. Take a positive sample interval `Δ` and
a positive sample count `N`. Some identities also hold for zero or negative
spacing. The error may be complex and correlated from sample to sample.
-/

namespace PhyslibQuantumOptics

open Complex

noncomputable section

/-- Mix with frequency `f` and average `N` consecutive samples of `E` taken
at spacing `Δ`. The additive error `e m` enters before mixing. -/
def sampledRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (e : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.range N, (E (m * Δ) + e m) * tone (-f) (m * Δ)) / (N : ℂ)

/-- Normalised Dirichlet response at `x` cycles per sample, with sign
convention `x = (reference frequency − signal frequency) * Δ`. -/
def sampleResponse (N : ℕ) (x : ℝ) : ℂ := dirichlet N x / N

/-- An exact alias has unit response for every nonempty record. -/
theorem sampleResponse_int {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : ∃ k : ℤ, x = k) :
    sampleResponse N x = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rw [sampleResponse, dirichlet_int, div_self (by exact_mod_cast hN.ne')]

/-- On the frequency grid of the record all non-alias contributions vanish. -/
theorem sampleResponse_zero {N : ℕ} {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k)
    (hgrid : ∃ k : ℤ, N * x = k) : sampleResponse N x = 0 := by
  rw [sampleResponse, dirichlet_eq_zero hx hgrid, zero_div]

/-- At a non-integer frequency difference in cycles per sample, the first
two phasors already fail to add in phase. Later samples cannot restore unit
response. This does not require a whole number of cycles in the record. -/
theorem norm_sampleResponse_lt_one {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) : ‖sampleResponse N x‖ < 1 := by
  have htwo : ‖1 + tone (-x) 1‖ < 2 := by
    have hp := parallelogram_law_with_norm ℂ (1 : ℂ) (tone (-x) 1)
    rw [norm_one, norm_tone] at hp
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (tone_ne_one_of_not_int hx).symm)
    nlinarith only [sq_pos_of_pos hn, hp]
  rw [sampleResponse, norm_div, norm_natCast, div_lt_one (by positivity), dirichlet]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, show tone (-x) 0 = 1 by simp [tone]]
  refine (norm_add_le _ _).trans_lt ?_
  have hrest : ‖∑ m ∈ Finset.range n, tone (-x) ↑(2 + m : ℕ)‖ ≤ n :=
    (norm_sum_le _ _).trans (by simp)
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact add_lt_add_of_lt_of_le htwo hrest

/-- Each signed line contributes its amplitude times the response at its
frequency separation from the reference, in cycles per sample. -/
theorem sampledRF_eq_sum (N : ℕ) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) :
    sampledRF N Δ f (rfSignal S c) 0 =
      ∑ ν ∈ S, c ν * sampleResponse N ((f - ν) * Δ) := by
  have he (m : ℕ) (ν : ℝ) :
      tone ν (m * Δ) * tone (-f) (m * Δ) = tone (-((f - ν) * Δ)) m := by
    rw [← tone_add_freq]
    unfold tone
    congr 1
    push_cast
    ring
  simp only [sampledRF, Pi.zero_apply, add_zero, rfSignal, Finset.sum_mul,
    mul_assoc, he]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [sampleResponse, dirichlet, ← Finset.mul_sum, mul_div_assoc]

/-- Lines whose difference from the reference is an integer multiple of
the sample rate. Both signs matter even for a real signal. -/
def rfAliases (S : Finset ℝ) (Δ f : ℝ) : Finset ℝ := by
  classical
  exact S.filter fun ν => ∃ k : ℤ, (f - ν) * Δ = k

/-- When every difference completes a whole number of cycles in `N Δ`,
the readout is exactly the coherent sum over the aliases of the reference. -/
theorem sampledRF_eq_alias_sum {N : ℕ} (hN : 0 < N) {Δ f : ℝ} {S : Finset ℝ}
    (hgrid : ∀ ν ∈ S, ∃ k : ℤ, N * ((f - ν) * Δ) = k) (c : ℝ → ℂ) :
    sampledRF N Δ f (rfSignal S c) 0 = ∑ ν ∈ rfAliases S Δ f, c ν := by
  classical
  rw [sampledRF_eq_sum, rfAliases, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν hν => ?_
  by_cases hx : ∃ k : ℤ, (f - ν) * Δ = k
  · rw [ite_eq_left hx, sampleResponse_int hN hx, mul_one]
  · rw [ite_eq_right hx, sampleResponse_zero hx (hgrid ν hν), mul_zero]

/-- A per-sample error of at most `ε` changes the complex readout by at
most `ε`. This bound requires no independence or zero-mean assumption. -/
theorem sampledRF_noise_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ)
    {e : ℕ → ℂ} {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
    ‖sampledRF N Δ f E e - sampledRF N Δ f E 0‖ ≤ ε := by
  simp only [sampledRF, Pi.zero_apply, add_zero, add_mul, Finset.sum_add_distrib,
    ← sub_div, add_sub_cancel_left, norm_div, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _m ∈ Finset.range N, ε := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [norm_mul, norm_tone, mul_one]
      exact he m (Finset.mem_range.mp hm)
    _ = _ := by simp [mul_comm]

/-- A coherent error at the reference frequency survives averaging
unchanged. Its magnitude at every sample is `‖z‖`, so the noise bound
is sharp for complex additive errors. -/
theorem sampledRF_coherent_error {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) (z : ℂ) :
    sampledRF N Δ f E (fun m => z * tone f (m * Δ)) = sampledRF N Δ f E 0 + z := by
  have he (t : ℝ) : z * tone f t * tone (-f) t = z := by
    rw [mul_assoc, ← tone_add_freq, add_neg_cancel, tone_zero_freq, mul_one]
  simp only [sampledRF, Pi.zero_apply, add_zero, add_mul, he, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_div]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]

end

end PhyslibQuantumOptics
