/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.FrequencyComb.Comb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Round

/-!
# Beat notes and the f-2f measurement of the carrier-envelope offset

## Model (assumptions, all explicit)

* **Square-law detector.** The photocurrent is proportional to `|E₁ + E₂|²`, the squared modulus
  of the total analytic field on the detector. This is the cycle average of the real-field
  intensity; dropping the terms at optical frequencies (detector bandwidth far below optical
  frequencies) is an assumption, not derived here. One polarisation and one transverse mode;
  imperfect spatial or polarisation overlap would only scale the cross term.
* **f-2f interferometer.** One pulse train `E` (period `T = 1/f_rep`, phase step `Δφ`) feeds two
  arms. Arm 1 (e.g. supercontinuum generation, then linear filters and delays) is a map of phase
  charge `1`; arm 2 (doubling of the long-wavelength part, then linear optics) has phase charge
  `2`. **That arm 1 has charge `1` is the one physical hypothesis** behind `f_beat = f_ceo`: it
  says supercontinuum generation is deterministic and time-invariant and keeps `f_rep` and
  `f_ceo`. It enters as the explicit hypothesis `hA : PhaseCovariant A 1`.

## Results

* `normSq_add_eq_beat` : `|u + v|² = |u|² + |v|² + 2 Re(conj u · v)`.
* `normSq_two_tones` / `normSq_two_tones_cos` : two tones `a e^{2πi f₁ t} + b e^{2πi f₂ t}` give
  `|a|² + |b|² + 2 |a| |b| cos(2π (f₂ - f₁) t + arg b - arg a)`: a beat at `f₂ - f₁`.
* `f2f_beat` : for any pulse train `E` and arms `A` (charge 1), `B` (charge 2), the cross term
  `conj (A E) · B E` is a pulse train with the *same* phase step `Δφ`, while `|A E|²` and
  `|B E|²` are `T`-periodic. So every candidate beat frequency between the arms sits at `f_ceo` modulo `f_rep`, and
  the self terms sit at multiples of `f_rep`.
* `combLine_two_sub_combLine` / `conj_combField_mul_combField` : the explicit comb version: the
  doubled comb (offset `2 f_ceo`) beats against the fundamental comb at
  `(k - j) f_rep + f_ceo`; every pair with `k = j` (in particular `2 fₙ` against `f₂ₙ`) beats at
  exactly `f_ceo`.
* `norm_beatAmplitude_le` : the `f_ceo` beat amplitude `C₀ = ∑ₖ conj aₖ bₖ` obeys
  `|C₀| ≤ √(∑ |aₖ|²) √(∑ |bₖ|²) = √(P₁ P₂)` (Cauchy–Schwarz).
* `exists_abs_combLine_le` : some candidate frequency `|j f_rep + f_ceo|` lies in `[0, f_rep / 2]`.
  This does not require a nonzero coefficient there; matched, nonzero teeth can cancel.
* `abs_combLine_neg` / `range_abs_combLine_neg` : `f_ceo` and `-f_ceo` give the same set of RF
  candidate beat frequencies. This identity concerns frequency locations, not amplitudes.

See `Lines.lean` for the Fourier-series step under its summability hypothesis and `Poisson.lean`
for line amplitudes under its decay and summability hypotheses. The finite comb results above do
not need either statement.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate Real

namespace PhyslibQuantumOptics

/-- Intensity of a superposition: `|u + v|² = |u|² + |v|² + 2 Re(conj u · v)`. -/
lemma normSq_add_eq_beat (u v : ℂ) :
    Complex.normSq (u + v) = Complex.normSq u + Complex.normSq v + 2 * (conj u * v).re := by
  rw [Complex.normSq_add, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

/-- Two tones beat at their frequency difference:
`|a e^{2πi f₁ t} + b e^{2πi f₂ t}|² = |a|² + |b|² + 2 Re(conj a · b · e^{2πi (f₂ - f₁) t})`. -/
theorem normSq_two_tones (a b : ℂ) (f₁ f₂ t : ℝ) :
    Complex.normSq (a * tone f₁ t + b * tone f₂ t) =
      Complex.normSq a + Complex.normSq b + 2 * (conj a * b * tone (f₂ - f₁) t).re := by
  rw [normSq_add_eq_beat, Complex.normSq_mul, Complex.normSq_mul, normSq_tone, normSq_tone,
    mul_one, mul_one, map_mul, conj_tone, sub_eq_neg_add, tone_add_freq]
  ring_nf

/-- The cross term of two tones in polar form. -/
lemma conj_mul_mul_tone (a b : ℂ) (f t : ℝ) :
    conj a * b * tone f t =
      ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp ((2 * π * f * t + (arg b - arg a) : ℝ) * I) := by
  have ca : conj a = (‖a‖ : ℂ) * Complex.exp ((-arg a : ℝ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  rw [ca]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
  rw [tone]
  have e : ((2 * π * f * t + (arg b - arg a) : ℝ) : ℂ) * I =
      (-arg a : ℝ) * I + (arg b : ℝ) * I + (2 * π * f * t : ℝ) * I := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_add]
  push_cast
  ring

/-- Two tones in cosine form: a beat of amplitude `2 |a| |b|` at `f₂ - f₁`. -/
theorem normSq_two_tones_cos (a b : ℂ) (f₁ f₂ t : ℝ) :
    Complex.normSq (a * tone f₁ t + b * tone f₂ t) =
      Complex.normSq a + Complex.normSq b +
        2 * ‖a‖ * ‖b‖ * Real.cos (2 * π * (f₂ - f₁) * t + (arg b - arg a)) := by
  rw [normSq_two_tones, conj_mul_mul_tone, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-! ### The f-2f beat for general pulse trains -/

/-- **f-2f beat.** Feed one pulse train `E` (period `T`, phase step `Δφ`) into an arm `A` of phase
charge `1` and an arm `B` of phase charge `2`. On a square-law detector,
`|A E + B E|² = |A E|² + |B E|² + 2 Re(conj (A E) · B E)`, where the self terms are `T`-periodic
(lines at multiples of `f_rep`) and the cross term is a pulse train with phase step `Δφ` (lines at
`f_ceo` modulo `f_rep`). The hypothesis `hA` (arm 1, e.g. the supercontinuum, keeps `f_ceo`) is
the physical input. -/
theorem f2f_beat {A B : (ℝ → ℂ) → ℝ → ℂ} (hA : PhaseCovariant A 1) (hB : PhaseCovariant B 2)
    {E : ℝ → ℂ} {T Δφ : ℝ} (hE : QuasiPeriodic E T Δφ) :
    QuasiPeriodic (fun t => conj (A E t) * B E t) T Δφ ∧
      Function.Periodic (fun t => Complex.normSq (A E t)) T ∧
      Function.Periodic (fun t => Complex.normSq (B E t)) T ∧
      ∀ t, Complex.normSq (A E t + B E t) = Complex.normSq (A E t) + Complex.normSq (B E t) +
        2 * (conj (A E t) * B E t).re := by
  have h1 := hA.quasiPeriodic hE
  have h2 := hB.quasiPeriodic hE
  refine ⟨?_, h1.normSq, h2.normSq, fun t => normSq_add_eq_beat _ _⟩
  have := h1.conj_mul h2
  convert this using 1
  push_cast
  ring

/-! ### The f-2f beat for explicit combs -/

/-- A line of the doubled comb (offset `2 fceo`) minus a line of the fundamental comb lies on the
fundamental comb: `(k frep + 2 fceo) - (j frep + fceo) = (k - j) frep + fceo`. -/
theorem combLine_two_sub_combLine (frep fceo : ℝ) (k j : ℤ) :
    combLine frep (2 * fceo) k - combLine frep fceo j = combLine frep fceo (k - j) := by
  simp only [combLine]
  push_cast
  ring

/-- Cross term between a fundamental comb field (`aⱼ`) and a doubled comb field (`bₖ`, offset
`2 fceo`): a sum of tones at `(k - j) frep + fceo`. -/
theorem conj_combField_mul_combField (frep fceo : ℝ) (s s' : Finset ℤ) (a b : ℤ → ℂ) (t : ℝ) :
    conj (combField frep fceo s a t) * combField frep (2 * fceo) s' b t =
      ∑ j ∈ s, ∑ k ∈ s', conj (a j) * b k * tone (combLine frep fceo (k - j)) t := by
  rw [combField, combField, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_tone, ← combLine_two_sub_combLine, sub_eq_neg_add, tone_add_freq]
  ring

/-- The amplitude of the beat at exactly `fceo` (the `k = j` terms of the cross term). -/
noncomputable def beatAmplitude (s : Finset ℤ) (a b : ℤ → ℂ) : ℂ := ∑ k ∈ s, conj (a k) * b k

/-- Cauchy–Schwarz bound on the `fceo` beat: `|C₀| ≤ √(∑ |aₖ|²) √(∑ |bₖ|²)`, i.e. `√(P₁ P₂)`
for the powers in the common band. -/
theorem norm_beatAmplitude_le (s : Finset ℤ) (a b : ℤ → ℂ) :
    ‖beatAmplitude s a b‖ ≤
      √(∑ k ∈ s, Complex.normSq (a k)) * √(∑ k ∈ s, Complex.normSq (b k)) := by
  calc ‖beatAmplitude s a b‖ ≤ ∑ k ∈ s, ‖conj (a k) * b k‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, ‖a k‖ * ‖b k‖ := by simp
    _ ≤ √(∑ k ∈ s, ‖a k‖ ^ 2) * √(∑ k ∈ s, ‖b k‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by simp [Complex.normSq_eq_norm_sq]

/-- A candidate frequency lies in `[0, frep / 2]`: `|j frep + fceo| ≤ frep / 2` for `j = -round (fceo/frep)`. -/
theorem exists_abs_combLine_le (frep fceo : ℝ) (hf : 0 < frep) :
    ∃ j : ℤ, |combLine frep fceo j| ≤ frep / 2 := by
  refine ⟨-round (fceo / frep), ?_⟩
  have h : combLine frep fceo (-round (fceo / frep)) = frep * (fceo / frep - round (fceo / frep)) := by
    simp only [combLine]
    push_cast
    field_simp
    ring
  rw [h, abs_mul, abs_of_pos hf]
  calc frep * |fceo / frep - round (fceo / frep)| ≤ frep * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round _) hf.le
    _ = frep / 2 := by ring

/-- Reflection preserves candidate RF frequency magnitudes: `|j frep + fceo| = |(-j) frep - fceo|`. -/
theorem abs_combLine_neg (frep fceo : ℝ) (j : ℤ) :
    |combLine frep (-fceo) (-j)| = |combLine frep fceo j| := by
  rw [← abs_neg]
  congr 1
  simp only [combLine]
  push_cast
  ring

/-- `fceo` and `-fceo` give the same set of candidate beat frequencies `|j frep ± fceo|`. -/
theorem range_abs_combLine_neg (frep fceo : ℝ) :
    Set.range (fun j => |combLine frep (-fceo) j|) = Set.range (fun j => |combLine frep fceo j|) := by
  ext f
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨-j, by simpa using abs_combLine_neg frep (-fceo) j⟩
  · rintro ⟨j, rfl⟩
    exact ⟨-j, abs_combLine_neg frep fceo j⟩

end PhyslibQuantumOptics
