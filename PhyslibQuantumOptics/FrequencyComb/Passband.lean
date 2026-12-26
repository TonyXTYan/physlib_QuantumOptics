/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Window

/-!
# Recovering a comb beat with a limited detector bandwidth

Take a positive carrier-envelope offset (CEO) below half the repetition
rate. A filter that rejects both signs of every frequency above this limit
can leave three tones. A finite observation at the CEO
picks up DC and the negative CEO as well as the positive CEO.
Rejecting DC and observing a whole number of half-cycles removes both
unwanted contributions.

* `ceoReadout_in_band` gives the exact readout with all three terms.
* `ceoReadout_ne_zero_iff` shows that even a short observation distinguishes
  a nonzero beat from cancellation if DC is rejected and the gains at
  opposite offsets are conjugates. This criterion assumes exact arithmetic.
* `ceoReadout_half_cycles` recovers the coherent matched-tooth sum times
  the gain at the CEO, provided the filter rejects DC.
* `two_tooth_dc_leakage` shows that a cancelled beat can still give a
  nonzero readout when DC passes.

The two combs are finite, with a common spatial mode and polarisation.
The detector is square-law and the RF response is in steady state. The
band edges in the examples are ideal. We use continuous observations
without sampling, start-up transients or noise.
-/

namespace PhyslibQuantumOptics

open Complex ComplexConjugate Real

noncomputable section

private theorem selfRFCoeff_neg (frep : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (ν : ℝ) :
    selfRFCoeff frep s a (-ν) = conj (selfRFCoeff frep s a ν) := by
  have h (j k : ℤ) : combLine frep 0 (k - j) = -ν ↔ combLine frep 0 (j - k) = ν := by
    rw [← neg_eq_iff_eq_neg]
    have he : -combLine frep 0 (k - j) = combLine frep 0 (j - k) := by
      unfold combLine
      push_cast
      ring
    rw [he]
  simp only [selfRFCoeff, crossRFCoeff, h, map_sum, apply_ite conj, map_mul, map_zero,
    Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- The negative line is the conjugate of the positive line, including the
contributions of the two arms separately. -/
theorem detectorRFCoeff_neg (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) :
    detectorRFCoeff frep fceo s u a b (-ν) = conj (detectorRFCoeff frep fceo s u a b ν) := by
  simp only [detectorRFCoeff, selfRFCoeff_neg, interferenceRFCoeff, neg_neg,
    map_add, Complex.conj_conj]
  ring

/-- Only the offset pair and DC can contribute in the first half-band.
This reduction applies to any response `W` as a function of signed
frequency difference, normalised to one at zero. -/
theorem ceo_weighted_sum {frep fceo : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) {W H : ℝ → ℂ} (hW : W 0 = 1)
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    (∑ ν ∈ detectorRFSet frep fceo s u,
      H ν * detectorRFCoeff frep fceo s u a b ν * W (ν - fceo)) =
      H fceo * beatAmplitude (s ∩ u) a b +
      H (-fceo) * conj (beatAmplitude (s ∩ u) a b) * W (-2 * fceo) +
      H 0 * detectorRFCoeff frep fceo s u a b 0 * W (-fceo) := by
  let S : Finset ℝ := {fceo, -fceo, 0}
  have hs : S ⊆ detectorRFSet frep fceo s u := by
    intro ν hν
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl <;> simp [detectorRFSet]
  rw [← Finset.sum_subset hs]
  · have hp : fceo ∉ ({-fceo, 0} : Finset ℝ) := by
      simp [hpos.ne', show fceo ≠ -fceo by linarith]
    have hn : -fceo ∉ ({0} : Finset ℝ) := by simp [hpos.ne']
    unfold S
    rw [Finset.sum_insert hp, Finset.sum_insert hn, Finset.sum_singleton,
      detectorRFCoeff_neg, detectorRFCoeff_at_ceo hpos hhalf, sub_self, hW,
      show -fceo - fceo = -2 * fceo by ring, zero_sub, mul_one, add_assoc]
  · intro ν _ hν
    by_cases h : frep < 2 * |ν|
    · rw [hband ν h, zero_mul, zero_mul]
    have hle := le_of_not_gt h
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hν
    have hz : detectorRFCoeff frep fceo s u a b ν = 0 := by
      rcases lt_or_gt_of_ne hν.2.2 with hneg | hpos'
      · rw [abs_of_neg hneg] at hle
        rw [← neg_neg ν, detectorRFCoeff_neg, detectorRFCoeff_eq_zero_off_ceo hpos hhalf
          (neg_pos.mpr hneg) hle (by exact mt neg_eq_iff_eq_neg.mp hν.2.1), map_zero]
      · rw [abs_of_pos hpos'] at hle
        exact detectorRFCoeff_eq_zero_off_ceo hpos hhalf hpos' hle hν.1 _ _ _ _
    rw [hz, mul_zero, zero_mul]

/-- In the first half-band a detector of limited bandwidth leaves just
the CEO, its reflection and DC. The two unwanted terms enter with frequency
differences `-2 fceo` and `-fceo`. -/
theorem ceoReadout_in_band {frep fceo T : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ}
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    rfReadout T fceo (filteredDetector H frep fceo s u a b) =
      H fceo * beatAmplitude (s ∩ u) a b +
      H (-fceo) * conj (beatAmplitude (s ∩ u) a b) * windowResponse T (-2 * fceo) +
      H 0 * detectorRFCoeff frep fceo s u a b 0 * windowResponse T (-fceo) := by
  rw [filteredDetector, rfReadout_eq_sum]
  exact ceo_weighted_sum hpos hhalf (windowResponse_zero hT) hband s u a b

/-- For any positive duration, a DC-rejecting filter confined to the first
half-band, with conjugate gains at opposite offsets, gives a nonzero
readout exactly when the gain and the coherent sum are both nonzero.
The reflected tone is strictly attenuated by the window, however short. -/
theorem ceoReadout_ne_zero_iff {frep fceo T : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ}
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
    (hpair : H (-fceo) = conj (H fceo)) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    rfReadout T fceo (filteredDetector H frep fceo s u a b) ≠ 0 ↔
      H fceo ≠ 0 ∧ beatAmplitude (s ∩ u) a b ≠ 0 := by
  rw [ceoReadout_in_band hpos hhalf hT hband, hzero, zero_mul, zero_mul, add_zero,
    hpair, ← map_mul, ← mul_ne_zero_iff]
  generalize H fceo * beatAmplitude (s ∩ u) a b = z
  constructor
  · exact fun hr hz => hr (by simp [hz])
  · intro hz h
    have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, Complex.norm_conj] at he
    have hlt := norm_windowResponse_lt_one hT (show -2 * fceo ≠ 0 by linarith)
    exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr hz) hlt).ne he.symm

/-- Once DC has been removed, any positive integer number of half-cycles
at the CEO recovers its coefficient times the gain. -/
theorem ceoReadout_half_cycles {frep fceo T : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ}
    (hband : ∀ ν, frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
    {n : ℤ} (hcycles : 2 * fceo * T = n) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    rfReadout T fceo (filteredDetector H frep fceo s u a b) =
      H fceo * beatAmplitude (s ∩ u) a b := by
  have h : windowResponse T (-2 * fceo) = 0 := by
    apply windowResponse_eq_zero (n := -n) (by linarith)
    rw [Int.cast_neg, ← hcycles]
    ring
  rw [ceoReadout_in_band hpos hhalf hT hband, h, hzero, mul_zero, add_zero, zero_mul,
    zero_mul, add_zero]

/-- Ideal unit-gain passband for both signs of frequency, from `L` to `B`
inclusive. Set `L = 0` to retain DC. -/
def rfBand (L B ν : ℝ) : ℂ := if L ≤ |ν| ∧ |ν| ≤ B then 1 else 0

/-- An upper band edge at or below half the repetition rate rejects
all frequencies of greater magnitude than half the repetition rate. -/
theorem rfBand_cutoff {B frep : ℝ} (h : 2 * B ≤ frep) (L ν : ℝ)
    (hν : frep < 2 * |ν|) : rfBand L B ν = 0 := by
  simp [rfBand, show ¬ |ν| ≤ B by linarith]

/-- At 100 MHz repetition and 20 MHz offset, the two in-phase matched
pairs give amplitude two in just 25 ns with a 1–50 MHz passband. Frequencies
are in MHz and time in microseconds. -/
theorem two_tooth_ceo_readout :
    rfReadout (1 / 40) 20 (filteredDetector (rfBand 1 50) 100 20
      {0, 1} {0, 1} (fun _ => 1) (fun _ => 1)) = 2 := by
  rw [ceoReadout_half_cycles (by norm_num) (by norm_num) (by norm_num)
    (rfBand_cutoff (by norm_num) 1) (by norm_num [rfBand]) (n := 1) (by norm_num)]
  norm_num [rfBand, beatAmplitude]

/-- With the signs of the doubled arm opposite, the two CEO amplitudes
cancel. For any observation duration only leakage from DC can remain if
the passband ends at 50 MHz. -/
theorem two_tooth_cancel_readout {T : ℝ} (hT : 0 < T) {H : ℝ → ℂ}
    (hband : ∀ ν, 100 < 2 * |ν| → H ν = 0) :
    rfReadout T 20 (filteredDetector H 100 20 {0, 1} {0, 1} (fun _ => 1)
      (fun k => if k = 0 then 1 else -1)) = H 0 * 4 * windowResponse T (-20) := by
  have dc : detectorRFCoeff 100 20 {0, 1} {0, 1} (fun _ => 1)
      (fun k => if k = 0 then 1 else -1) 0 = 4 := by
    simp only [detectorRFCoeff, selfRFCoeff, interferenceRFCoeff, crossRFCoeff,
      Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by simp), Finset.sum_singleton]
    norm_num [combLine]
  rw [ceoReadout_in_band (by norm_num) (by norm_num) hT hband, Finset.inter_self,
    beatAmplitude_two_tooth_cancel, dc, map_zero, mul_zero, mul_zero, zero_mul, zero_add,
    zero_add]

/-- For the cancelled line, a 25 ns observation gives a nonzero reading
of `-8i/π` with a 0–50 MHz low-pass. A 1–50 MHz passband gives zero. -/
theorem two_tooth_dc_leakage :
    let readBand (L : ℝ) := rfReadout (1 / 40) 20
      (filteredDetector (rfBand L 50) 100 20 {0, 1} {0, 1} (fun _ => 1)
        (fun k => if k = 0 then 1 else -1))
    readBand 0 = -8 * I / π ∧ readBand 0 ≠ 0 ∧ readBand 1 = 0 := by
  have ht : tone (-20) (1 / 40) = -1 := by
    rw [tone, show 2 * π * (-20) * (1 / 40) = -π by ring, ofReal_neg, neg_mul,
      Complex.exp_neg_pi_mul_I]
  have he : windowResponse (1 / 40) (-20) = -2 * I / π := by
    rw [windowResponse_eq (by norm_num), ht]
    push_cast
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
    ring_nf
    simp [I_sq]
  dsimp only
  rw [two_tooth_cancel_readout (by norm_num) (rfBand_cutoff (by norm_num) 0),
    two_tooth_cancel_readout (by norm_num) (rfBand_cutoff (by norm_num) 1), he]
  norm_num [rfBand, I_ne_zero, Real.pi_pos.ne']
  ring

end

end PhyslibQuantumOptics
