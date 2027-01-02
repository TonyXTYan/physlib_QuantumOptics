# Beat notes and the f-2f measurement of the carrier-envelope offset

Module `PhyslibQuantumOptics.FrequencyComb.BeatNote`, source [`PhyslibQuantumOptics/FrequencyComb/BeatNote.lean`](../../../PhyslibQuantumOptics/FrequencyComb/BeatNote.lean).

## Model (assumptions, all explicit)

* **Square-law detector.** The photocurrent is proportional to `|E₁ + E₂|²`, the squared modulus
  of the total analytic field on the detector. This is the cycle average of the real-field
  intensity; dropping the terms at optical frequencies (detector bandwidth far below optical
  frequencies) is an assumption, not derived here. One polarisation and one transverse mode;
  imperfect spatial or polarisation overlap would only scale the cross term.
* **f-2f interferometer.** One pulse train `E` (period `T = 1/f_rep`, phase step `Δφ`) feeds two
  arms. Arm 1 (e.g. supercontinuum generation, then linear filters and delays) is a map of phase
  charge `1`; arm 2 (doubling of the long-wavelength part, then linear optics) has phase charge
  `2`. The hypothesis `hA : PhaseCovariant A 1` models a time-invariant supercontinuum
  stage that preserves the phase step under a global phase change.

## Results

* `normSq_add_eq_beat` : `|u + v|² = |u|² + |v|² + 2 Re(conj u · v)`.
* `normSq_two_tones` / `normSq_two_tones_cos` : two tones `a e^{2πi f₁ t} + b e^{2πi f₂ t}` give
  `|a|² + |b|² + 2 |a| |b| cos(2π (f₂ - f₁) t + arg b - arg a)`: a beat at `f₂ - f₁`.
* `f2f_beat` : for any pulse train `E` and arms `A` (charge 1), `B` (charge 2), the cross term
  `conj (A E) · B E` is a pulse train with the *same* phase step `Δφ`, while `|A E|²` and
  `|B E|²` are `T`-periodic. The allowed frequencies of the complex cross term are
  `f_ceo` modulo `f_rep`. Taking its real part also gives the reflected frequencies.
* `combLine_two_sub_combLine` / `conj_combField_mul_combField` : the explicit comb version: the
  doubled comb (offset `2 f_ceo`) beats against the fundamental comb at
  `(k - j) f_rep + f_ceo`; every pair with `k = j` (in particular `2 fₙ` against `f₂ₙ`) beats at
  exactly `f_ceo`.
* `norm_beatAmplitude_le` : the `f_ceo` beat amplitude `C₀ = ∑ₖ conj aₖ bₖ` obeys
  `|C₀| ≤ √(∑ |aₖ|²) √(∑ |bₖ|²) = √(P₁ P₂)` (Cauchy–Schwarz).
* `exists_abs_combLine_le` : some candidate frequency `|j f_rep + f_ceo|` lies in `[0, f_rep / 2]`.
  Matched, nonzero teeth can cancel. See `Detection.lean` for the exact coefficient.
* `abs_combLine_neg` / `range_abs_combLine_neg` : `f_ceo` and `-f_ceo` give the same set of RF
  candidate beat frequencies. The amplitudes may differ.

See `Lines.lean` for the Fourier-series step under its summability hypothesis and `Poisson.lean`
for line amplitudes under its decay and summability hypotheses. The finite comb results above do
not need either statement.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.normSq_add_eq_beat`

Intensity of a superposition: `|u + v|² = |u|² + |v|² + 2 Re(conj u · v)`.

```lean
theorem PhyslibQuantumOptics.normSq_add_eq_beat (u v : ℂ) :
  Complex.normSq (u + v) = Complex.normSq u + Complex.normSq v + 2 * ((starRingEnd ℂ) u * v).re
```

### `PhyslibQuantumOptics.normSq_two_tones`

Two tones beat at their frequency difference:
`|a e^{2πi f₁ t} + b e^{2πi f₂ t}|² = |a|² + |b|² + 2 Re(conj a · b · e^{2πi (f₂ - f₁) t})`.

```lean
theorem PhyslibQuantumOptics.normSq_two_tones (a b : ℂ) (f₁ f₂ t : ℝ) :
  Complex.normSq (a * PhyslibQuantumOptics.tone f₁ t + b * PhyslibQuantumOptics.tone f₂ t) =
    Complex.normSq a + Complex.normSq b +
      2 * ((starRingEnd ℂ) a * b * PhyslibQuantumOptics.tone (f₂ - f₁) t).re
```

### `PhyslibQuantumOptics.conj_mul_mul_tone`

The cross term of two tones in polar form.

```lean
theorem PhyslibQuantumOptics.conj_mul_mul_tone (a b : ℂ) (f t : ℝ) :
  (starRingEnd ℂ) a * b * PhyslibQuantumOptics.tone f t =
    ↑(‖a‖ * ‖b‖) * Complex.exp (↑(2 * Real.pi * f * t + (b.arg - a.arg)) * Complex.I)
```

### `PhyslibQuantumOptics.normSq_two_tones_cos`

Two tones in cosine form: a beat of amplitude `2 |a| |b|` at `f₂ - f₁`.

```lean
theorem PhyslibQuantumOptics.normSq_two_tones_cos (a b : ℂ) (f₁ f₂ t : ℝ) :
  Complex.normSq (a * PhyslibQuantumOptics.tone f₁ t + b * PhyslibQuantumOptics.tone f₂ t) =
    Complex.normSq a + Complex.normSq b +
      2 * ‖a‖ * ‖b‖ * Real.cos (2 * Real.pi * (f₂ - f₁) * t + (b.arg - a.arg))
```

### The f-2f beat for general pulse trains

### `PhyslibQuantumOptics.f2f_beat`

**f-2f beat.** Feed one pulse train `E` (period `T`, phase step `Δφ`) into an arm `A` of phase
charge `1` and an arm `B` of phase charge `2`. On a square-law detector,
`|A E + B E|² = |A E|² + |B E|² + 2 Re(conj (A E) · B E)`, where the self terms are `T`-periodic
and the complex cross term is a pulse train with phase step `Δφ`. The phase charges of both
arms are hypotheses. The phase step alone gives no lower bound on a line amplitude.

```lean
theorem PhyslibQuantumOptics.f2f_beat {A B : (ℝ → ℂ) → ℝ → ℂ} (hA : PhyslibQuantumOptics.PhaseCovariant A 1)
  (hB : PhyslibQuantumOptics.PhaseCovariant B 2) {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => (starRingEnd ℂ) (A E t) * B E t) T Δφ ∧
    Function.Periodic (fun t => Complex.normSq (A E t)) T ∧
      Function.Periodic (fun t => Complex.normSq (B E t)) T ∧
        ∀ (t : ℝ),
          Complex.normSq (A E t + B E t) =
            Complex.normSq (A E t) + Complex.normSq (B E t) +
              2 * ((starRingEnd ℂ) (A E t) * B E t).re
```

Hypotheses:

- `hA : PhyslibQuantumOptics.PhaseCovariant A 1`
- `hB : PhyslibQuantumOptics.PhaseCovariant B 2`
- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### The f-2f beat for explicit combs

### `PhyslibQuantumOptics.combLine_two_sub_combLine`

A line of the doubled comb (offset `2 fceo`) minus a line of the fundamental comb lies on the
fundamental comb: `(k frep + 2 fceo) - (j frep + fceo) = (k - j) frep + fceo`.

```lean
theorem PhyslibQuantumOptics.combLine_two_sub_combLine (frep fceo : ℝ) (k j : ℤ) :
  PhyslibQuantumOptics.combLine frep (2 * fceo) k - PhyslibQuantumOptics.combLine frep fceo j =
    PhyslibQuantumOptics.combLine frep fceo (k - j)
```

### `PhyslibQuantumOptics.conj_combField_mul_combField`

Cross term between a fundamental comb field (`aⱼ`) and a doubled comb field (`bₖ`, offset
`2 fceo`): a sum of tones at `(k - j) frep + fceo`.

```lean
theorem PhyslibQuantumOptics.conj_combField_mul_combField (frep fceo : ℝ) (s s' : Finset ℤ) (a b : ℤ → ℂ)
  (t : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumOptics.combField frep fceo s a t) *
      PhyslibQuantumOptics.combField frep (2 * fceo) s' b t =
    ∑ j ∈ s,
      ∑ k ∈ s',
        (starRingEnd ℂ) (a j) * b k *
          PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine frep fceo (k - j)) t
```

### `PhyslibQuantumOptics.beatAmplitude`

The amplitude of the beat at exactly `fceo` (the `k = j` terms of the cross term).

```lean
def PhyslibQuantumOptics.beatAmplitude (s : Finset ℤ) (a b : ℤ → ℂ) : ℂ
```

Definition:

```lean
noncomputable def beatAmplitude (s : Finset ℤ) (a b : ℤ → ℂ) : ℂ := ∑ k ∈ s, conj (a k) * b k
```

### `PhyslibQuantumOptics.norm_beatAmplitude_le`

Cauchy–Schwarz bound on the `fceo` beat: `|C₀| ≤ √(∑ |aₖ|²) √(∑ |bₖ|²)`, i.e. `√(P₁ P₂)`
for the powers in the common band.

```lean
theorem PhyslibQuantumOptics.norm_beatAmplitude_le (s : Finset ℤ) (a b : ℤ → ℂ) :
  ‖PhyslibQuantumOptics.beatAmplitude s a b‖ ≤
    √(∑ k ∈ s, Complex.normSq (a k)) * √(∑ k ∈ s, Complex.normSq (b k))
```

### `PhyslibQuantumOptics.exists_abs_combLine_le`

A candidate frequency lies in `[0, frep / 2]`: `|j frep + fceo| ≤ frep / 2` for `j = -round (fceo/frep)`.

```lean
theorem PhyslibQuantumOptics.exists_abs_combLine_le (frep fceo : ℝ) (hf : 0 < frep) :
  ∃ j, |PhyslibQuantumOptics.combLine frep fceo j| ≤ frep / 2
```

Hypotheses:

- `hf : 0 < frep`

### `PhyslibQuantumOptics.abs_combLine_neg`

Reflection preserves candidate RF frequency magnitudes: `|j frep + fceo| = |(-j) frep - fceo|`.

```lean
theorem PhyslibQuantumOptics.abs_combLine_neg (frep fceo : ℝ) (j : ℤ) :
  |PhyslibQuantumOptics.combLine frep (-fceo) (-j)| = |PhyslibQuantumOptics.combLine frep fceo j|
```

### `PhyslibQuantumOptics.range_abs_combLine_neg`

`fceo` and `-fceo` give the same set of candidate beat frequencies `|j frep ± fceo|`.

```lean
theorem PhyslibQuantumOptics.range_abs_combLine_neg (frep fceo : ℝ) :
  (Set.range fun j => |PhyslibQuantumOptics.combLine frep (-fceo) j|) =
    Set.range fun j => |PhyslibQuantumOptics.combLine frep fceo j|
```
