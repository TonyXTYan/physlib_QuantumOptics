/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.BeatNote

/-!
# When the finite f–2f beat survives

For the ideal square-law detector, the cross term is `Z + conj Z`, where
`Z = conj (A E) * B E`. Its signed RF coefficient is the sum of the terms
of `Z` at that frequency and the conjugates of its terms at the opposite
frequency. The self terms have frequencies on the repetition lattice.

* `detectorRFCoeff_reconstruct` recovers the ideal intensity at every time.
* `detectorRFCoeff_at_ceo_ne_zero_iff` gives the exact condition for a line
  at the carrier-envelope offset (CEO) strictly between zero and half the
  repetition rate. At either endpoint the contributions can coincide.
* `detectorRFCoeff_two_tooth_cancel` shows that even two perfectly
  overlapping sets of teeth can leave the whole positive half-band empty.

The coefficients group exact frequencies of finite combs in a single mode.
Detector bandwidth, sampling and noise are outside this model.
-/

namespace PhyslibQuantumOptics

open Complex ComplexConjugate

noncomputable section

/-- Coefficient obtained by grouping the finite cross-term tones of
`conj_combField_mul_combField` at a given signed frequency. -/
def crossRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  ∑ j ∈ s, ∑ k ∈ u,
    if combLine frep fceo (k - j) = ν then conj (a j) * b k else 0

/-- Only matching teeth enter the direct CEO coefficient. Off-diagonal
pairs give displaced copies on the repetition lattice. -/
theorem crossRFCoeff_at_ceo {frep fceo : ℝ} (hf : frep ≠ 0)
    (s u : Finset ℤ) (a b : ℤ → ℂ) :
    crossRFCoeff frep fceo s u a b fceo = beatAmplitude (s ∩ u) a b := by
  classical
  have h (j k : ℤ) : combLine frep fceo (k - j) = fceo ↔ k = j := by
    constructor
    · intro he
      have hz : ((k - j : ℤ) : ℝ) * frep = 0 := by
        unfold combLine at he
        linarith
      have hkj : k - j = 0 := by
        exact_mod_cast (mul_eq_zero.mp hz).resolve_right hf
      exact sub_eq_zero.mp hkj
    · rintro rfl
      simp [combLine]
  simp only [crossRFCoeff, h]
  have hu : s ∩ u = s.filter (fun j => j ∈ u) := by
    ext j
    simp
  rw [beatAmplitude, hu, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.sum_ite_eq']

/-- A signed coefficient of the physical real interference term `2 Re Z`.
The second contribution is required because the detector current is real. -/
def interferenceRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  crossRFCoeff frep fceo s u a b ν + conj (crossRFCoeff frep fceo s u a b (-ν))

/-- If no opposite-frequency tooth folds into the chosen CEO, the
interference coefficient is the coherent matched-tooth sum. This condition
excludes DC and half-repetition-rate collisions. For a positive CEO below
half the repetition rate it is satisfied. The full detector has the same
coefficient whenever its self terms do not contribute at CEO. -/
theorem interferenceRFCoeff_at_ceo {frep fceo : ℝ} (hf : frep ≠ 0)
    (hAlias : ∀ m : ℤ, combLine frep fceo m ≠ -fceo)
    (s u : Finset ℤ) (a b : ℤ → ℂ) :
    interferenceRFCoeff frep fceo s u a b fceo = beatAmplitude (s ∩ u) a b := by
  simp [interferenceRFCoeff, crossRFCoeff_at_ceo hf,
    show crossRFCoeff frep fceo s u a b (-fceo) = 0 by simp [crossRFCoeff, hAlias]]

/-- No repetition harmonic equals a frequency strictly between adjacent harmonics. -/
private theorem rep_harmonic_ne_of_between_zero {frep ν : ℝ} (hν : 0 < ν)
    (hlt : ν < frep) (m : ℤ) : (m : ℝ) * frep ≠ ν := by
  have hr : 0 ≤ frep := by linarith
  intro he
  by_cases hm : m ≤ 0
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have hprod := mul_nonpos_of_nonpos_of_nonneg hm' hr
    linarith
  · have hm' : (1 : ℤ) ≤ m := by omega
    have hm'' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
    have hprod := mul_le_mul_of_nonneg_right hm'' hr
    linarith

/-- Same-arm intensity coefficient, grouping differences of the teeth of one field.
Its frequencies lie on the repetition lattice, independent of the arm's offset. -/
def selfRFCoeff (frep : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (ν : ℝ) : ℂ :=
  crossRFCoeff frep 0 s s a a ν

/-- Signed RF coefficient of the full ideal square-law signal, including self terms. -/
def detectorRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  selfRFCoeff frep s a ν + selfRFCoeff frep u b ν +
    interferenceRFCoeff frep fceo s u a b ν

private theorem sum_grouped_tones {s u : Finset ℤ} {S : Finset ℝ} (f : ℤ → ℤ → ℝ)
    (w : ℤ → ℤ → ℂ) (hS : ∀ j ∈ s, ∀ k ∈ u, f j k ∈ S) (t : ℝ) :
    ∑ ν ∈ S, (∑ j ∈ s, ∑ k ∈ u, if f j k = ν then w j k else 0) * tone ν t =
      ∑ j ∈ s, ∑ k ∈ u, w j k * tone (f j k) t := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [ite_mul, Finset.sum_ite_eq, hS j hj k hk]

/-- Summing the grouped coefficients against their tones gives exactly the
square-law intensity. The finite set `S` may include extra frequencies, provided
it contains both sets of self differences and both signs of each cross difference. -/
theorem detectorRFCoeff_reconstruct {frep fceo : ℝ} {s u : Finset ℤ} (a b : ℤ → ℂ)
    {S : Finset ℝ}
    (hs : ∀ j ∈ s, ∀ k ∈ s, combLine frep 0 (k - j) ∈ S)
    (hu : ∀ j ∈ u, ∀ k ∈ u, combLine frep 0 (k - j) ∈ S)
    (hc : ∀ j ∈ s, ∀ k ∈ u, combLine frep fceo (k - j) ∈ S ∧
      -combLine frep fceo (k - j) ∈ S) (t : ℝ) :
    ∑ ν ∈ S, detectorRFCoeff frep fceo s u a b ν * tone ν t =
      (Complex.normSq (combField frep fceo s a t + combField frep (2 * fceo) u b t) : ℂ) := by
  have self (v : Finset ℤ) (c : ℤ → ℂ) (offset : ℝ)
      (hv : ∀ j ∈ v, ∀ k ∈ v, combLine frep 0 (k - j) ∈ S) :
      ∑ ν ∈ S, selfRFCoeff frep v c ν * tone ν t =
        (Complex.normSq (combField frep offset v c t) : ℂ) := by
    unfold selfRFCoeff crossRFCoeff
    rw [sum_grouped_tones (fun j k => combLine frep 0 (k - j))
      (fun j k => conj (c j) * c k) hv, normSq_combField, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have cross : ∑ ν ∈ S, crossRFCoeff frep fceo s u a b ν * tone ν t =
      conj (combField frep fceo s a t) * combField frep (2 * fceo) u b t := by
    rw [conj_combField_mul_combField]
    exact sum_grouped_tones (fun j k => combLine frep fceo (k - j))
      (fun j k => conj (a j) * b k) (fun j hj k hk => (hc j hj k hk).1) t
  have reflected : ∑ ν ∈ S, conj (crossRFCoeff frep fceo s u a b (-ν)) * tone ν t =
      conj (conj (combField frep fceo s a t) * combField frep (2 * fceo) u b t) := by
    rw [conj_combField_mul_combField]
    simp only [crossRFCoeff, map_sum, apply_ite conj, map_zero,
      ← neg_eq_iff_eq_neg, map_mul, Complex.conj_conj, conj_tone]
    exact sum_grouped_tones (fun j k => -combLine frep fceo (k - j))
      (fun j k => a j * conj (b k)) (fun j hj k hk => (hc j hj k hk).2) t
  simp only [detectorRFCoeff, interferenceRFCoeff, add_mul, Finset.sum_add_distrib]
  rw [self s a fceo hs, self u b (2 * fceo) hu, cross, reflected]
  simp only [Complex.normSq_eq_conj_mul_self, map_add, map_mul, Complex.conj_conj]
  ring

/-- In the open first half-band the CEO is isolated from both self terms and
the reflected cross family, so the full coefficient equals the matched-line sum. -/
theorem detectorRFCoeff_at_ceo {frep fceo : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    detectorRFCoeff frep fceo s u a b fceo = beatAmplitude (s ∩ u) a b := by
  have hfrep : frep ≠ 0 := by linarith
  have hSelf (m : ℤ) : combLine frep 0 m ≠ fceo := by
    simpa [combLine] using rep_harmonic_ne_of_between_zero hpos (by linarith) m
  have hAlias (m : ℤ) : combLine frep fceo m ≠ -fceo := by
    intro he
    apply rep_harmonic_ne_of_between_zero (show 0 < 2 * fceo by linarith) hhalf (-m)
    simp only [combLine] at he
    push_cast
    linarith
  have hzero (v : Finset ℤ) (c : ℤ → ℂ) : selfRFCoeff frep v c fceo = 0 := by
    simp [selfRFCoeff, crossRFCoeff, hSelf]
  rw [detectorRFCoeff, hzero s a, hzero u b, zero_add, zero_add,
    interferenceRFCoeff_at_ceo hfrep hAlias]

/-- In the isolated first half-band, an ideal CEO line survives if and only
if the coherent sum over the common teeth is nonzero. -/
theorem detectorRFCoeff_at_ceo_ne_zero_iff {frep fceo : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (s u : Finset ℤ) (a b : ℤ → ℂ) :
    detectorRFCoeff frep fceo s u a b fceo ≠ 0 ↔ beatAmplitude (s ∩ u) a b ≠ 0 := by
  rw [detectorRFCoeff_at_ceo hpos hhalf]

/-- With the CEO strictly inside the first half-band, it is the only possible
positive tone in that band, including its upper edge. -/
theorem detectorRFCoeff_eq_zero_off_ceo {frep fceo ν : ℝ} (hpos : 0 < fceo)
    (hhalf : 2 * fceo < frep) (hν : 0 < ν) (hle : 2 * ν ≤ frep) (hne : ν ≠ fceo)
    (s u : Finset ℤ) (a b : ℤ → ℂ) : detectorRFCoeff frep fceo s u a b ν = 0 := by
  have hSelf (m : ℤ) : combLine frep 0 m ≠ ν := by
    simpa [combLine] using rep_harmonic_ne_of_between_zero hν (by linarith) m
  have hDirect (m : ℤ) : combLine frep fceo m ≠ ν := by
    intro he
    unfold combLine at he
    rcases hne.lt_or_gt with h | h
    · apply rep_harmonic_ne_of_between_zero (frep := frep) (sub_pos.mpr h) (by linarith) (-m)
      push_cast
      linarith
    · apply rep_harmonic_ne_of_between_zero (frep := frep) (sub_pos.mpr h) (by linarith) m
      linarith
  have hReflected (m : ℤ) : combLine frep fceo m ≠ -ν := by
    intro he
    unfold combLine at he
    apply rep_harmonic_ne_of_between_zero (frep := frep) (add_pos hpos hν) (by linarith) (-m)
    push_cast
    linarith
  simp [detectorRFCoeff, selfRFCoeff, interferenceRFCoeff, crossRFCoeff,
    hSelf, hDirect, hReflected]

/-- Two overlapping tooth pairs with opposite amplitudes cancel at CEO,
even though neither pair has zero amplitude. -/
theorem beatAmplitude_two_tooth_cancel :
    beatAmplitude ({0, 1} : Finset ℤ) (fun _ => 1) (fun k => if k = 0 then 1 else -1) = 0 := by
  norm_num [beatAmplitude, Finset.sum_insert]

/-- For `f_rep = 100 MHz`, `f_ceo = 20 MHz` and opposite signs in the doubled
arm, the ideal intensity has no positive line up to and including 50 MHz. -/
theorem detectorRFCoeff_two_tooth_cancel {ν : ℝ} (hν : 0 < ν) (hle : ν ≤ 50) :
    detectorRFCoeff 100 20 {0, 1} {0, 1} (fun _ => 1)
      (fun k => if k = 0 then 1 else -1) ν = 0 := by
  by_cases he : ν = 20
  · subst ν
    rw [detectorRFCoeff_at_ceo (by norm_num) (by norm_num), Finset.inter_self]
    exact beatAmplitude_two_tooth_cancel
  exact detectorRFCoeff_eq_zero_off_ceo (by norm_num) (by norm_num) hν (by linarith) he _ _ _ _

/-- In the cancellation example two higher-frequency lines remain. -/
theorem detectorRFCoeff_two_tooth_sidebands :
    let c := detectorRFCoeff 100 20 {0, 1} {0, 1} (fun _ => 1)
      (fun k => if k = 0 then 1 else -1)
    c 80 = 1 ∧ c 120 = -1 := by
  simp only [detectorRFCoeff, selfRFCoeff, interferenceRFCoeff, crossRFCoeff,
    Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by simp), Finset.sum_singleton]
  norm_num [combLine]

end

end PhyslibQuantumOptics
