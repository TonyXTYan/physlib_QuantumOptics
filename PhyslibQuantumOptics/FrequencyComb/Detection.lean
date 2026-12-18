/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.FrequencyComb.BeatNote

/-!
# When the finite f–2f beat survives

For the ideal square-law detector, the cross term is `Z + conj Z`, where
`Z = conj (A E) * B E`. Its signed RF coefficient is the sum of the terms
of `Z` at that frequency and the conjugates of its terms at the opposite
frequency. The self terms have frequencies on the repetition lattice.
These definitions group the explicit finite sums, not sampled FFT bins.
They say nothing about detector gain, noise, resolution, or SNR.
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
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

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

/-- Sufficient nonzero condition for the ideal interference line, with
finite combs and absence of an opposite-frequency alias. -/
theorem interferenceRFCoeff_at_ceo_ne_zero {frep fceo : ℝ} (hf : frep ≠ 0)
    (hAlias : ∀ m : ℤ, combLine frep fceo m ≠ -fceo)
    (s u : Finset ℤ) (a b : ℤ → ℂ) (hBeat : beatAmplitude (s ∩ u) a b ≠ 0) :
    interferenceRFCoeff frep fceo s u a b fceo ≠ 0 := by
  rwa [interferenceRFCoeff_at_ceo hf hAlias]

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
  crossRFCoeff frep 0 s s a ν

/-- Signed RF coefficient of the full ideal square-law signal, including self terms. -/
def detectorRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  selfRFCoeff frep s a ν + selfRFCoeff frep u b ν +
    interferenceRFCoeff frep fceo s u a b ν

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

/-- Two overlapping tooth pairs with opposite amplitudes cancel at CEO,
even though neither pair has zero amplitude. -/
theorem beatAmplitude_two_tooth_cancel :
    beatAmplitude ({0, 1} : Finset ℤ) (fun _ => 1) (fun k => if k = 0 then 1 else -1) = 0 := by
  norm_num [beatAmplitude, Finset.sum_insert]

end

end PhyslibQuantumOptics
