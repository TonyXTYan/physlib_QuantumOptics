# Absolute optical frequency from a comb

Module `PhyslibQuantumOptics.FrequencyComb.AbsoluteFrequency`, source [`PhyslibQuantumOptics/FrequencyComb/AbsoluteFrequency.lean`](../../../PhyslibQuantumOptics/FrequencyComb/AbsoluteFrequency.lean).

## Model (assumptions, all explicit)

* A continuous-wave laser at frequency `f_cw` beats against comb line `n` (frequency
  `fₙ = n f_rep + f_ceo`) on a square-law detector. The RF beat is at `f_beat = |f_cw - fₙ|`
  (`normSq_two_tones` in `BeatNote.lean`), so it fixes `f_cw` only up to the sign of
  `f_cw - fₙ` and the mode number `n`.
* A coarse measurement (e.g. a wavemeter) reads `w` with `|w - f_cw| < f_rep / 2`. The sign of
  `f_cw - fₙ` is taken as known (e.g. from the direction the beat moves when `f_rep` is tuned);
  it enters as the sign `σ ∈ {1, -1}`.

## Results

* `eq_add_or_eq_sub_of_abs_sub` : `|f_cw - fₙ| = f_beat` gives `f_cw = fₙ + f_beat` or
  `f_cw = fₙ - f_beat`.
* `modeNumber_unique` : two mode numbers that both place `n f_rep + c` within `f_rep / 2` of
  the same reading `w` are equal.
* `modeNumber_eq_round` : the mode number is `round ((w - c) / f_rep)`, with
  `c = f_ceo + σ f_beat`; so `f_cw = round ((w - c)/f_rep) f_rep + c` (`absoluteFrequency_eq`).

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.eq_add_or_eq_sub_of_abs_sub`

A beat of `fbeat` against a line at `f` means `fcw = f + fbeat` or `fcw = f - fbeat`.

```lean
theorem PhyslibQuantumOptics.eq_add_or_eq_sub_of_abs_sub {fcw f fbeat : ℝ} (h : |fcw - f| = fbeat) :
  fcw = f + fbeat ∨ fcw = f - fbeat
```

Hypotheses:

- `h : |fcw - f| = fbeat`

### `PhyslibQuantumOptics.modeNumber_unique`

**Mode-number uniqueness.** If `n f_rep + c` and `n' f_rep + c` both lie within `f_rep / 2`
of the reading `w`, then `n = n'`.

```lean
theorem PhyslibQuantumOptics.modeNumber_unique {frep c w : ℝ} (hf : 0 < frep) {n n' : ℤ}
  (hn : |w - (↑n * frep + c)| ≤ frep / 2) (hn' : |w - (↑n' * frep + c)| < frep / 2) : n = n'
```

Hypotheses:

- `hf : 0 < frep`
- `hn : |w - (↑n * frep + c)| ≤ frep / 2`
- `hn' : |w - (↑n' * frep + c)| < frep / 2`

### `PhyslibQuantumOptics.modeNumber_eq_round`

The mode number is `round ((w - c) / f_rep)` whenever the reading `w` is within `f_rep / 2`
of `n f_rep + c`.

```lean
theorem PhyslibQuantumOptics.modeNumber_eq_round {frep c w : ℝ} (hf : 0 < frep) {n : ℤ}
  (hn : |w - (↑n * frep + c)| < frep / 2) : round ((w - c) / frep) = n
```

Hypotheses:

- `hf : 0 < frep`
- `hn : |w - (↑n * frep + c)| < frep / 2`

### `PhyslibQuantumOptics.absoluteFrequency_eq`

**Absolute frequency.** A continuous-wave laser beating at `fbeat` against line `n` of a comb
(`fcw - fₙ = σ fbeat`), read by a wavemeter to better than `f_rep / 2`, has
`fcw = n f_rep + f_ceo + σ f_beat` with `n = round ((w - f_ceo - σ f_beat) / f_rep)`.

```lean
theorem PhyslibQuantumOptics.absoluteFrequency_eq {frep fceo fbeat σ fcw w : ℝ} (hf : 0 < frep) {n : ℤ}
  (hbeat : fcw - PhyslibQuantumOptics.combLine frep fceo n = σ * fbeat)
  (hw : |w - fcw| < frep / 2) :
  fcw =
    PhyslibQuantumOptics.combLine frep fceo (round ((w - (fceo + σ * fbeat)) / frep)) + σ * fbeat
```

Hypotheses:

- `hf : 0 < frep`
- `hbeat : fcw - PhyslibQuantumOptics.combLine frep fceo n = σ * fbeat`
- `hw : |w - fcw| < frep / 2`
