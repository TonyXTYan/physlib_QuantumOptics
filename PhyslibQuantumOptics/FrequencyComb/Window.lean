/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Detection
import PhyslibQuantumOptics.FrequencyComb.Lines
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A finite observation of the f–2f detector

Multiplying the current by a reference tone and averaging over a time `T`
measures a complex amplitude. Even a perfect reference at the carrier-envelope
offset (CEO) picks up other tones when the observation is short.

* `rfReadout_eq_sum` evaluates the integral as a sum over signed RF lines.
* `rfReadout_error_le` bounds leakage from the other lines by a weighted
  sum that decreases as `1/T`.
* `filteredDetector_unity` recovers the full square-law signal for unit gain.
* `ceoReadout_error_le` compares the measured CEO amplitude with the
  coherent sum over matching optical teeth, including the gain at the CEO.

The two finite combs share a spatial mode and polarisation. The RF stage is
in steady state with a specified complex gain at each signed frequency.
For a real output, gains at opposite frequencies should be conjugates.
The observation is continuous, noiseless and starts at time zero.
-/

namespace PhyslibQuantumOptics

open Complex Real

noncomputable section

/-- Complex amplitude read by mixing with frequency `f` and averaging from
zero to `T`. An observation requires `0 < T`. -/
def rfReadout (T f : ℝ) (E : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..T, E t * tone (-f) t) / (T : ℂ)

/-- Response of a rectangular window of duration `T` to a unit tone at
frequency difference `d`, in cycles per unit time. -/
def windowResponse (T d : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..T, tone d t) / (T : ℂ)

/-- A tone exactly at the reference frequency has unit response. -/
@[simp] theorem windowResponse_zero {T : ℝ} (hT : 0 < T) : windowResponse T 0 = 1 := by
  simp only [windowResponse, tone_zero_freq, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_one]
  exact div_self (by exact_mod_cast hT.ne')

/-- The signed frequency difference determines both the amplitude and phase
of the unwanted contribution. -/
theorem windowResponse_eq {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
    windowResponse T d = (tone d T - 1) / ((2 * π * d : ℝ) * I * (T : ℂ)) := by
  have hc : (↑(2 * π * d : ℝ) * I : ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  have he (t : ℝ) : tone d t = Complex.exp (↑(2 * π * d : ℝ) * I * t) := by
    rw [tone, ofReal_mul, mul_right_comm]
  simp only [windowResponse, he, integral_exp_mul_complex hc, ofReal_zero, mul_zero,
    Complex.exp_zero, div_div]

/-- An unwanted tone with an integer number of nonzero difference cycles
within the window contributes exactly zero. -/
theorem windowResponse_eq_zero {T d : ℝ} (hd : d ≠ 0) {n : ℤ} (hn : d * T = n) :
    windowResponse T d = 0 := by
  have h : tone d T = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨n, ?_⟩
    rw [mul_assoc (2 * π), hn]
    push_cast
    ring
  rw [windowResponse_eq hd, h, sub_self, zero_div]

/-- At positive duration the magnitude is the absolute value of the sinc function. -/
theorem norm_windowResponse_eq {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
    ‖windowResponse T d‖ = |Real.sin (π * d * T)| / |π * d * T| := by
  rw [windowResponse_eq hd, tone, mul_comm _ I, norm_div,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    mul_right_comm _ I (T : ℂ), ← ofReal_mul, norm_mul, norm_I, mul_one,
    norm_real, Real.norm_eq_abs, show 2 * π * d * T = 2 * (π * d * T) by ring,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), abs_mul, abs_mul,
    mul_div_mul_left _ _ (by norm_num : |(2 : ℝ)| ≠ 0)]

/-- Any positive observation time strictly attenuates an off-frequency tone. -/
theorem norm_windowResponse_lt_one {T d : ℝ} (hT : 0 < T) (hd : d ≠ 0) :
    ‖windowResponse T d‖ < 1 := by
  have h : π * d * T ≠ 0 := by positivity
  rw [norm_windowResponse_eq hd, div_lt_one (abs_pos.mpr h)]
  exact Real.abs_sin_lt_abs h

/-- Leakage per unit amplitude at a nonzero frequency difference. -/
theorem norm_windowResponse_le {T d : ℝ} (hT : 0 < T) (hd : d ≠ 0) :
    ‖windowResponse T d‖ ≤ 1 / (π * |d| * T) := by
  rw [norm_windowResponse_eq hd, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- A signal with finite signed spectrum `S` and coefficients `c`. -/
def rfSignal (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ := ∑ ν ∈ S, c ν * tone ν t

/-- The readout is a coherent sum of the individual window responses. -/
theorem rfReadout_eq_sum (T f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) :
    rfReadout T f (rfSignal S c) = ∑ ν ∈ S, c ν * windowResponse T (ν - f) := by
  have he (t : ℝ) : rfSignal S c t * tone (-f) t =
      ∑ ν ∈ S, c ν * tone (ν - f) t := by
    simp only [rfSignal, Finset.sum_mul, mul_assoc, ← tone_add_freq, sub_eq_add_neg]
  unfold rfReadout
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun ν t => c ν * tone (ν - f) t)
    (fun ν _ => (continuous_const.mul (continuous_tone (ν - f))).intervalIntegrable _ _),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun ν _ => by
    rw [intervalIntegral.integral_const_mul, windowResponse, mul_div_assoc]

/-- Bound on the leakage into `f` from all the other signed lines. -/
def rfLeakage (T f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) : ℝ :=
  ∑ ν ∈ S.erase f, ‖c ν‖ / (π * |ν - f| * T)

/-- The readout differs from the target coefficient by at most the sum of
the other amplitudes weighted by the inverse frequency separation. -/
theorem rfReadout_error_le {T f : ℝ} (hT : 0 < T) {S : Finset ℝ} (hf : f ∈ S)
    (c : ℝ → ℂ) : ‖rfReadout T f (rfSignal S c) - c f‖ ≤ rfLeakage T f S c := by
  rw [rfReadout_eq_sum, ← Finset.sum_erase_add _ _ hf, sub_self, windowResponse_zero hT,
    mul_one, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν hν => ?_)
  rw [norm_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (norm_windowResponse_le hT (sub_ne_zero.mpr (Finset.mem_erase.mp hν).1)) (norm_nonneg _)

/-- A sufficient condition for the measured amplitude to clear a chosen
threshold despite all the other lines, with no assumptions on their phases. -/
theorem rfReadout_gt {T f τ : ℝ} (hT : 0 < T) {S : Finset ℝ} (hf : f ∈ S)
    {c : ℝ → ℂ} (h : τ + rfLeakage T f S c < ‖c f‖) :
    τ < ‖rfReadout T f (rfSignal S c)‖ := by
  have he := rfReadout_error_le hT hf c
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (c f) (rfReadout T f (rfSignal S c))]

/-- Frequencies to include in the finite sum for the f–2f detector. These
are candidates only. We include DC and both signs of the CEO even when
the corresponding coefficients vanish. -/
def detectorRFSet (frep fceo : ℝ) (s u : Finset ℤ) : Finset ℝ :=
  let lines (v w : Finset ℤ) (f : ℝ) :=
    (v ×ˢ w).image (fun p => combLine frep f (p.2 - p.1))
  {0, fceo, -fceo} ∪ lines s s 0 ∪ lines u u 0 ∪ lines s u fceo ∪
    (lines s u fceo).image Neg.neg

/-- Current after an RF stage with steady-state gain `H ν` at each signed
frequency `ν`. Filtering takes place before the observation window. -/
def filteredDetector (H : ℝ → ℂ) (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) : ℝ → ℂ :=
  rfSignal (detectorRFSet frep fceo s u)
    (fun ν => H ν * detectorRFCoeff frep fceo s u a b ν)

/-- With unit gain the RF sum is exactly the optical intensity, including
the self terms and both signs of the beat frequencies. -/
theorem filteredDetector_unity (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (t : ℝ) :
    filteredDetector (fun _ => 1) frep fceo s u a b t =
      (Complex.normSq (combField frep fceo s a t + combField frep (2 * fceo) u b t) : ℂ) := by
  simp only [filteredDetector, rfSignal, one_mul]
  apply detectorRFCoeff_reconstruct
  · intro j hj k hk
    simp only [detectorRFSet, Finset.mem_union]
    exact .inl (.inl (.inl (.inr (Finset.mem_image.mpr
      ⟨(j, k), Finset.mem_product.mpr ⟨hj, hk⟩, rfl⟩))))
  · intro j hj k hk
    simp only [detectorRFSet, Finset.mem_union]
    exact .inl (.inl (.inr (Finset.mem_image.mpr
      ⟨(j, k), Finset.mem_product.mpr ⟨hj, hk⟩, rfl⟩)))
  · intro j hj k hk
    simp only [detectorRFSet, Finset.mem_union]
    have hm : combLine frep fceo (k - j) ∈ (s ×ˢ u).image
        (fun p => combLine frep fceo (p.2 - p.1)) :=
      Finset.mem_image.mpr ⟨(j, k), Finset.mem_product.mpr ⟨hj, hk⟩, rfl⟩
    exact ⟨.inl (.inr hm), .inr (Finset.mem_image_of_mem _ hm)⟩

/-- For an offset in the open first half-band the target coefficient is
the gain times the coherent sum over the matched teeth. The leakage bound
also includes any DC, reflected and sideband contributions passed by `H`. -/
theorem ceoReadout_error_le {frep fceo T : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (hT : 0 < T) (s u : Finset ℤ) (a b : ℤ → ℂ) (H : ℝ → ℂ) :
    ‖rfReadout T fceo (filteredDetector H frep fceo s u a b) -
      H fceo * beatAmplitude (s ∩ u) a b‖ ≤
      rfLeakage T fceo (detectorRFSet frep fceo s u)
        (fun ν => H ν * detectorRFCoeff frep fceo s u a b ν) := by
  rw [← detectorRFCoeff_at_ceo hpos hhalf]
  exact rfReadout_error_le hT (by simp [detectorRFSet]) _

end

end PhyslibQuantumOptics
