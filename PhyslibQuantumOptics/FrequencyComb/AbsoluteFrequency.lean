/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.FrequencyComb.Comb
import Mathlib.Algebra.Order.Round

/-!
# Absolute optical frequency from a comb

## Model (assumptions, all explicit)

* A continuous-wave laser at frequency `f_cw` beats against comb line `n` (frequency
  `fₙ = n f_rep + f_ceo`) on a square-law detector. The RF beat is at `f_beat = |f_cw - fₙ|`
  (`normSq_two_tones` in `BeatNote.lean`), so it fixes `f_cw` only up to the sign of
  `f_cw - fₙ` and the mode number `n`.
* A coarse measurement (e.g. a wavemeter) reads `w` with `|w - f_cw| < f_rep / 2`. The sign of
  `f_cw - fₙ` is taken as known (e.g. from the direction the beat moves when `f_rep` is tuned);
  it enters as the sign `σ ∈ {1, -1}`. The comb and signed beat inputs are exact in this model;
  the wavemeter bound is not a composite measurement uncertainty. In particular, an error in
  `f_rep` moves the predicted optical line by `n` times that error.

## Results

* `eq_add_or_eq_sub_of_abs_sub` : `|f_cw - fₙ| = f_beat` gives `f_cw = fₙ + f_beat` or
  `f_cw = fₙ - f_beat`.
* `modeNumber_unique` : two mode numbers that both place `n f_rep + c` within `f_rep / 2` of
  the same reading `w` are equal.
* `modeNumber_eq_round` : the mode number is `round ((w - c) / f_rep)`, with
  `c = f_ceo + σ f_beat`; so `f_cw = round ((w - c)/f_rep) f_rep + c` (`absoluteFrequency_eq`).

All results are fully proved (no `sorry`, no extra axioms).
-/

namespace PhyslibQuantumOptics

/-- A beat of `fbeat` against a line at `f` means `fcw = f + fbeat` or `fcw = f - fbeat`. -/
theorem eq_add_or_eq_sub_of_abs_sub {fcw f fbeat : ℝ} (h : |fcw - f| = fbeat) :
    fcw = f + fbeat ∨ fcw = f - fbeat := by
  rcases abs_eq (h ▸ abs_nonneg _ : 0 ≤ fbeat) |>.1 h with h' | h'
  · left; linarith
  · right; linarith

/-- **Mode-number uniqueness.** If `n f_rep + c` and `n' f_rep + c` both lie within `f_rep / 2`
of the reading `w`, then `n = n'`. -/
theorem modeNumber_unique {frep c w : ℝ} (hf : 0 < frep) {n n' : ℤ}
    (hn : |w - (n * frep + c)| ≤ frep / 2) (hn' : |w - (n' * frep + c)| < frep / 2) :
    n = n' := by
  have h : |((n : ℝ) - n') * frep| < frep := by
    calc |((n : ℝ) - n') * frep| = |(w - (n' * frep + c)) - (w - (n * frep + c))| := by
          congr 1; ring
      _ ≤ |w - (n' * frep + c)| + |w - (n * frep + c)| := abs_sub _ _
      _ < frep / 2 + frep / 2 := by linarith
      _ = frep := by ring
  rw [abs_mul, abs_of_pos hf] at h
  have h1 : |((n - n' : ℤ) : ℝ)| < 1 := by
    push_cast
    nlinarith [abs_nonneg ((n : ℝ) - n')]
  have h2 : |n - n'| < 1 := by exact_mod_cast h1
  rw [abs_lt] at h2
  omega

/-- The mode number is `round ((w - c) / f_rep)` whenever the reading `w` is within `f_rep / 2`
of `n f_rep + c`. -/
theorem modeNumber_eq_round {frep c w : ℝ} (hf : 0 < frep) {n : ℤ}
    (hn : |w - (n * frep + c)| < frep / 2) : round ((w - c) / frep) = n := by
  refine modeNumber_unique (c := c) (w := w) hf ?_ hn
  have h := abs_sub_round ((w - c) / frep)
  have e : w - (round ((w - c) / frep) * frep + c) =
      frep * ((w - c) / frep - round ((w - c) / frep)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hf]
  nlinarith

/-- **Absolute frequency.** A continuous-wave laser beating at `fbeat` against line `n` of a comb
(`fcw - fₙ = σ fbeat`), read by a wavemeter to better than `f_rep / 2`, has
`fcw = n f_rep + f_ceo + σ f_beat` with `n = round ((w - f_ceo - σ f_beat) / f_rep)`. -/
theorem absoluteFrequency_eq {frep fceo fbeat σ fcw w : ℝ} (hf : 0 < frep) {n : ℤ}
    (hbeat : fcw - combLine frep fceo n = σ * fbeat) (hw : |w - fcw| < frep / 2) :
    fcw = combLine frep fceo (round ((w - (fceo + σ * fbeat)) / frep)) + σ * fbeat := by
  have hfcw : fcw = n * frep + (fceo + σ * fbeat) := by
    simp only [combLine] at hbeat
    linarith
  rw [modeNumber_eq_round hf (hfcw ▸ hw), combLine]
  linarith

end PhyslibQuantumOptics
