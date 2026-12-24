# Optical frequency combs, the carrier-envelope phase and second-harmonic generation

Module `PhyslibQuantumOptics.FrequencyComb.Comb`, source [`PhyslibQuantumOptics/FrequencyComb/Comb.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Comb.lean).

## Conventions (assumptions, all explicit)

* **Analytic signal.** A field at a fixed plane, in one polarisation and one transverse mode, is
  the complex analytic signal `E : ℝ → ℂ` (the real field is `re E`). A positive-frequency
  component at frequency `f` (in Hz, not rad/s) is `tone f t = exp(2π i f t)`, Mathlib's Fourier
  sign convention.
* **Pulse train.** A train of pulses with period `T` whose pulses differ only by a constant phase
  step `Δφ` (the carrier-envelope phase slip) is a `QuasiPeriodic E T Δφ` field:
  `E (t + T) = exp(i Δφ) E t` for every `t`. With `f_rep = 1 / T`, the offset is
  `f_ceo = Δφ f_rep / (2π)`, defined modulo `f_rep` because `Δφ` is defined modulo `2π`.
  Flipping the sign convention of the carrier phase flips the sign of `f_ceo`.
* **Comb field.** A field made of finitely many comb lines `fₙ = n f_rep + f_ceo` is
  `combField f_rep f_ceo s a t = ∑ n ∈ s, aₙ exp(2π i fₙ t)`.

## Results

* `tone_add_freq`, `tone_add_time`, `conj_tone`, `norm_tone` : algebra of single tones.
* `combField_quasiPeriodic` : a comb field is a pulse train, `E (t + 1/f_rep) = exp(i Δφ) E t`
  with `Δφ = cepSlip f_rep f_ceo = 2π f_ceo / f_rep`.
* `QuasiPeriodic.mul_tone_periodic` : conversely, for any pulse train,
  `t ↦ exp(-2π i f_ceo t) E t` is `T`-periodic. (Expanding that periodic function in a Fourier
  series gives lines at `f_ceo + j f_rep`; that last step is **not** formalised here.)
* `QuasiPeriodic.mul`, `.conjugate`, `.conj_mul`, `.normSq` : phase steps add under products, change
  sign under conjugation, and cancel in `|E|²` (which is therefore `T`-periodic: no offset).
* `PhaseCovariant S q` : a map on fields that commutes with time translation and has *phase charge*
  `q`, `S[e^{iθ} h] = e^{iqθ} S[h]`. `PhaseCovariant.quasiPeriodic` : such a map turns phase step
  `Δφ` into `q Δφ`, so offset `f_ceo` into `q f_ceo`. Instances: `id` and time delays (`q = 1`,
  linear time-invariant optics), the instantaneous square `E ↦ E²` (`q = 2`, second-harmonic and
  sum-frequency generation of the analytic field), `E ↦ |E|²` (`q = 0`, difference-frequency
  generation / optical rectification); charges multiply under composition.
* `two_mul_combLine_sub` : the f-2f identity `2 fₙ - f₂ₙ = f_ceo`.
* `combLine_add_combLine` : `fₙ + fₘ = (n + m) f_rep + 2 f_ceo`, and `combField_sq` : the square
  of a comb field is a comb field with the same `f_rep` and offset `2 f_ceo`.
* `combLine_sub_combLine` : difference frequencies `fₙ - fₘ = (n - m) f_rep` carry no offset.
* `re_sq` : the square of the real field is `(re (E²) + |E|²) / 2`, the second-harmonic and
  difference-frequency parts of an instantaneous `χ⁽²⁾` response.
* `combLine_add_mul` / `range_combLine_add_mul` : `f_ceo` and `f_ceo + k f_rep` give the same set
  of lines (relabelled), so only `f_ceo mod f_rep` is physical.
* `combField_sub_time` : a delay `τ` multiplies each amplitude by `exp(-2π i fₙ τ)`; line
  frequencies are unchanged.

All results are fully proved (no `sorry`, no extra axioms).

### Single tones

### `PhyslibQuantumOptics.normSq_exp_ofReal_mul_I'`

```lean
theorem PhyslibQuantumOptics.normSq_exp_ofReal_mul_I' (x : ℝ) :
  Complex.normSq (Complex.exp (↑x * Complex.I)) = 1
```

### `PhyslibQuantumOptics.tone`

Unit-amplitude positive-frequency component at frequency `f` (Hz): `exp(2π i f t)`.

```lean
def PhyslibQuantumOptics.tone (f t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def tone (f t : ℝ) : ℂ := Complex.exp ((2 * π * f * t : ℝ) * I)
```

### `PhyslibQuantumOptics.tone_add_freq`

```lean
theorem PhyslibQuantumOptics.tone_add_freq (f g t : ℝ) :
  PhyslibQuantumOptics.tone (f + g) t =
    PhyslibQuantumOptics.tone f t * PhyslibQuantumOptics.tone g t
```

### `PhyslibQuantumOptics.tone_add_time`

```lean
theorem PhyslibQuantumOptics.tone_add_time (f t s : ℝ) :
  PhyslibQuantumOptics.tone f (t + s) =
    PhyslibQuantumOptics.tone f t * PhyslibQuantumOptics.tone f s
```

### `PhyslibQuantumOptics.tone_zero_freq`

```lean
theorem PhyslibQuantumOptics.tone_zero_freq (t : ℝ) : PhyslibQuantumOptics.tone 0 t = 1
```

### `PhyslibQuantumOptics.conj_tone`

```lean
theorem PhyslibQuantumOptics.conj_tone (f t : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumOptics.tone f t) = PhyslibQuantumOptics.tone (-f) t
```

### `PhyslibQuantumOptics.norm_tone`

```lean
theorem PhyslibQuantumOptics.norm_tone (f t : ℝ) : ‖PhyslibQuantumOptics.tone f t‖ = 1
```

### `PhyslibQuantumOptics.normSq_tone`

```lean
theorem PhyslibQuantumOptics.normSq_tone (f t : ℝ) : Complex.normSq (PhyslibQuantumOptics.tone f t) = 1
```

### `PhyslibQuantumOptics.conj_tone_mul_tone`

`conj (tone f t) * tone f t = 1`.

```lean
theorem PhyslibQuantumOptics.conj_tone_mul_tone (f t : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumOptics.tone f t) * PhyslibQuantumOptics.tone f t = 1
```

### `PhyslibQuantumOptics.tone_add_time'`

Advancing a tone by `T` multiplies it by the phase `exp(2π i f T)`.

```lean
theorem PhyslibQuantumOptics.tone_add_time' (f t T : ℝ) :
  PhyslibQuantumOptics.tone f (t + T) =
    Complex.exp (↑(2 * Real.pi * f * T) * Complex.I) * PhyslibQuantumOptics.tone f t
```

### Pulse trains (quasi-periodic fields)

### `PhyslibQuantumOptics.QuasiPeriodic`

A pulse train with period `T` and pulse-to-pulse phase step `Δφ`:
`E (t + T) = exp(i Δφ) E t` for all `t`.

```lean
def PhyslibQuantumOptics.QuasiPeriodic (E : ℝ → ℂ) (T Δφ : ℝ) : Prop
```

Definition:

```lean
def QuasiPeriodic (E : ℝ → ℂ) (T Δφ : ℝ) : Prop :=
  ∀ t, E (t + T) = Complex.exp (Δφ * I) * E t
```

### `PhyslibQuantumOptics.QuasiPeriodic.funext_shift`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.funext_shift {E : ℝ → ℂ} {T Δφ : ℝ}
  (h : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  (fun t => E (t + T)) = fun t => Complex.exp (↑Δφ * Complex.I) * E t
```

Hypotheses:

- `h : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.add`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.add {E F : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ)
  (hF : PhyslibQuantumOptics.QuasiPeriodic F T Δφ) : PhyslibQuantumOptics.QuasiPeriodic (E + F) T Δφ
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hF : PhyslibQuantumOptics.QuasiPeriodic F T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.const_mul`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.const_mul {E : ℝ → ℂ} {T Δφ : ℝ} (c : ℂ)
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => c * E t) T Δφ
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.sum`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.sum.{u_1} {T Δφ : ℝ} {ι : Type u_1} (s : Finset ι)
  {G : ι → ℝ → ℂ} (h : ∀ i ∈ s, PhyslibQuantumOptics.QuasiPeriodic (G i) T Δφ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => ∑ i ∈ s, G i t) T Δφ
```

Hypotheses:

- `h : ∀ i ∈ s, PhyslibQuantumOptics.QuasiPeriodic (G i) T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.mul`

Phase steps add under (pointwise) products.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.mul {E F : ℝ → ℂ} {T Δφ Δψ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ)
  (hF : PhyslibQuantumOptics.QuasiPeriodic F T Δψ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => E t * F t) T (Δφ + Δψ)
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hF : PhyslibQuantumOptics.QuasiPeriodic F T Δψ`

### `PhyslibQuantumOptics.QuasiPeriodic.conjugate`

Conjugation reverses the phase step.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.conjugate {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => (starRingEnd ℂ) (E t)) T (-Δφ)
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.conj_mul`

Cross term of two pulse trains: `conj E · F` has phase step `Δψ - Δφ`.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.conj_mul {E F : ℝ → ℂ} {T Δφ Δψ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ)
  (hF : PhyslibQuantumOptics.QuasiPeriodic F T Δψ) :
  PhyslibQuantumOptics.QuasiPeriodic (fun t => (starRingEnd ℂ) (E t) * F t) T (Δψ - Δφ)
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hF : PhyslibQuantumOptics.QuasiPeriodic F T Δψ`

### `PhyslibQuantumOptics.QuasiPeriodic.normSq`

`|E|²` has phase step `0`: it is `T`-periodic, with lines at multiples of `1/T` only.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.normSq {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  Function.Periodic (fun t => Complex.normSq (E t)) T
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### `PhyslibQuantumOptics.QuasiPeriodic.periodic_of_zero`

A pulse train with phase step `0` is periodic.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.periodic_of_zero {E : ℝ → ℂ} {T : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T 0) : Function.Periodic E T
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T 0`

### `PhyslibQuantumOptics.QuasiPeriodic.mul_tone_periodic`

Removing the offset: with `f_ceo = Δφ / (2π T)`, `t ↦ exp(-2π i f_ceo t) E t` is
`T`-periodic. Its Fourier series (not formalised here) has lines at `j / T`, so `E` has lines at
`f_ceo + j / T`.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.mul_tone_periodic {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) (hT : T ≠ 0) :
  Function.Periodic (fun t => PhyslibQuantumOptics.tone (-(Δφ / (2 * Real.pi * T))) t * E t) T
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hT : T ≠ 0`

### `PhyslibQuantumOptics.QuasiPeriodic.of_tone`

A single tone is a pulse train with phase step `2π f T` for any period `T`.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.of_tone (f T : ℝ) :
  PhyslibQuantumOptics.QuasiPeriodic (PhyslibQuantumOptics.tone f) T (2 * Real.pi * f * T)
```

### Maps with phase charge `q`

### `PhyslibQuantumOptics.PhaseCovariant`

A map on fields that commutes with time translation and has phase charge `q`:
`S[e^{iθ} h] = e^{iqθ} S[h]`. Linear time-invariant optics (filters, dispersion, delay) has
`q = 1`, second-harmonic and sum-frequency generation `q = 2`, difference-frequency generation
`q = 0`.

```lean
structure PhyslibQuantumOptics.PhaseCovariant (S : (ℝ → ℂ) → ℝ → ℂ) (q : ℤ) : Prop
```

Definition:

```lean
structure PhaseCovariant (S : (ℝ → ℂ) → ℝ → ℂ) (q : ℤ) : Prop where
  shift : ∀ (h : ℝ → ℂ) (τ t : ℝ), S (fun t => h (t + τ)) t = S h (t + τ)
  phase : ∀ (h : ℝ → ℂ) (θ t : ℝ),
    S (fun t => Complex.exp (θ * I) * h t) t = Complex.exp ((q * θ : ℝ) * I) * S h t
```

### `PhyslibQuantumOptics.PhaseCovariant.quasiPeriodic`

A map of phase charge `q` turns a pulse train with phase step `Δφ` into one with phase step
`q Δφ` (same period): offset `f_ceo` becomes `q f_ceo`.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.quasiPeriodic {S : (ℝ → ℂ) → ℝ → ℂ} {q : ℤ}
  (hS : PhyslibQuantumOptics.PhaseCovariant S q) {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) :
  PhyslibQuantumOptics.QuasiPeriodic (S E) T (↑q * Δφ)
```

Hypotheses:

- `hS : PhyslibQuantumOptics.PhaseCovariant S q`
- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`

### `PhyslibQuantumOptics.PhaseCovariant.phase_funext`

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.phase_funext {S : (ℝ → ℂ) → ℝ → ℂ} {q : ℤ}
  (hS : PhyslibQuantumOptics.PhaseCovariant S q) (h : ℝ → ℂ) (θ : ℝ) :
  (S fun t => Complex.exp (↑θ * Complex.I) * h t) = fun t =>
    Complex.exp (↑(↑q * θ) * Complex.I) * S h t
```

Hypotheses:

- `hS : PhyslibQuantumOptics.PhaseCovariant S q`

### `PhyslibQuantumOptics.PhaseCovariant.id`

The identity has phase charge `1`.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.id : PhyslibQuantumOptics.PhaseCovariant (fun h => h) 1
```

### `PhyslibQuantumOptics.PhaseCovariant.delay`

A time delay `τ` has phase charge `1`.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.delay (τ : ℝ) :
  PhyslibQuantumOptics.PhaseCovariant (fun h t => h (t - τ)) 1
```

### `PhyslibQuantumOptics.PhaseCovariant.sq`

Instantaneous second-harmonic generation of the analytic field, `E ↦ E²`, has charge `2`.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.sq : PhyslibQuantumOptics.PhaseCovariant (fun h t => h t ^ 2) 2
```

### `PhyslibQuantumOptics.PhaseCovariant.normSq`

`E ↦ |E|²` (difference-frequency generation, optical rectification) has charge `0`.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.normSq :
  PhyslibQuantumOptics.PhaseCovariant (fun h t => ↑(Complex.normSq (h t))) 0
```

### `PhyslibQuantumOptics.PhaseCovariant.comp`

Charges multiply under composition.

```lean
theorem PhyslibQuantumOptics.PhaseCovariant.comp {S R : (ℝ → ℂ) → ℝ → ℂ} {p q : ℤ}
  (hS : PhyslibQuantumOptics.PhaseCovariant S p) (hR : PhyslibQuantumOptics.PhaseCovariant R q) :
  PhyslibQuantumOptics.PhaseCovariant (fun h => R (S h)) (q * p)
```

Hypotheses:

- `hS : PhyslibQuantumOptics.PhaseCovariant S p`
- `hR : PhyslibQuantumOptics.PhaseCovariant R q`

### Comb lines

### `PhyslibQuantumOptics.combLine`

The `n`-th line of a comb with repetition rate `frep` and offset `fceo`:
`fₙ = n frep + fceo`.

```lean
def PhyslibQuantumOptics.combLine (frep fceo : ℝ) (n : ℤ) : ℝ
```

Definition:

```lean
def combLine (frep fceo : ℝ) (n : ℤ) : ℝ := n * frep + fceo
```

### `PhyslibQuantumOptics.two_mul_combLine_sub`

The f-2f identity: `2 fₙ - f₂ₙ = f_ceo`.

```lean
theorem PhyslibQuantumOptics.two_mul_combLine_sub (frep fceo : ℝ) (n : ℤ) :
  2 * PhyslibQuantumOptics.combLine frep fceo n - PhyslibQuantumOptics.combLine frep fceo (2 * n) =
    fceo
```

### `PhyslibQuantumOptics.combLine_add_combLine`

Sum frequencies of two comb lines sit on a comb with the same `frep` and offset `2 fceo`.

```lean
theorem PhyslibQuantumOptics.combLine_add_combLine (frep fceo : ℝ) (n m : ℤ) :
  PhyslibQuantumOptics.combLine frep fceo n + PhyslibQuantumOptics.combLine frep fceo m =
    PhyslibQuantumOptics.combLine frep (2 * fceo) (n + m)
```

### `PhyslibQuantumOptics.combLine_sub_combLine`

Difference frequencies of two comb lines carry no offset.

```lean
theorem PhyslibQuantumOptics.combLine_sub_combLine (frep fceo : ℝ) (n m : ℤ) :
  PhyslibQuantumOptics.combLine frep fceo n - PhyslibQuantumOptics.combLine frep fceo m =
    PhyslibQuantumOptics.combLine frep 0 (n - m)
```

### `PhyslibQuantumOptics.combLine_add_mul`

Changing `fceo` by a multiple of `frep` relabels the lines.

```lean
theorem PhyslibQuantumOptics.combLine_add_mul (frep fceo : ℝ) (k n : ℤ) :
  PhyslibQuantumOptics.combLine frep (fceo + ↑k * frep) n =
    PhyslibQuantumOptics.combLine frep fceo (n + k)
```

### `PhyslibQuantumOptics.range_combLine_add_mul`

Only `fceo mod frep` is physical: `fceo` and `fceo + k frep` give the same set of lines.

```lean
theorem PhyslibQuantumOptics.range_combLine_add_mul (frep fceo : ℝ) (k : ℤ) :
  Set.range (PhyslibQuantumOptics.combLine frep (fceo + ↑k * frep)) =
    Set.range (PhyslibQuantumOptics.combLine frep fceo)
```

### Comb fields

### `PhyslibQuantumOptics.combField`

A field made of finitely many comb lines: `∑ n ∈ s, aₙ exp(2π i fₙ t)`.

```lean
def PhyslibQuantumOptics.combField (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def combField (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * tone (combLine frep fceo n) t
```

### `PhyslibQuantumOptics.cepSlip`

The carrier-envelope phase slip per pulse, `Δφ = 2π fceo / frep`.

```lean
def PhyslibQuantumOptics.cepSlip (frep fceo : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cepSlip (frep fceo : ℝ) : ℝ := 2 * π * fceo / frep
```

### `PhyslibQuantumOptics.tone_combLine_inv`

One period `1/frep` advances the comb line `fₙ` by the phase `2π n + Δφ`, i.e. by `Δφ`.

```lean
theorem PhyslibQuantumOptics.tone_combLine_inv (frep fceo : ℝ) (hf : frep ≠ 0) (n : ℤ) :
  PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine frep fceo n) (1 / frep) =
    Complex.exp (↑(PhyslibQuantumOptics.cepSlip frep fceo) * Complex.I)
```

Hypotheses:

- `hf : frep ≠ 0`

### `PhyslibQuantumOptics.combField_quasiPeriodic`

A comb field is a pulse train with period `1/frep` and phase step `2π fceo / frep`.

```lean
theorem PhyslibQuantumOptics.combField_quasiPeriodic (frep fceo : ℝ) (hf : frep ≠ 0) (s : Finset ℤ)
  (a : ℤ → ℂ) :
  PhyslibQuantumOptics.QuasiPeriodic (PhyslibQuantumOptics.combField frep fceo s a) (1 / frep)
    (PhyslibQuantumOptics.cepSlip frep fceo)
```

Hypotheses:

- `hf : frep ≠ 0`

### `PhyslibQuantumOptics.combField_periodic`

The comb field with no offset is periodic with period `1/frep`.

```lean
theorem PhyslibQuantumOptics.combField_periodic (frep : ℝ) (hf : frep ≠ 0) (s : Finset ℤ) (a : ℤ → ℂ) :
  Function.Periodic (PhyslibQuantumOptics.combField frep 0 s a) (1 / frep)
```

Hypotheses:

- `hf : frep ≠ 0`

### `PhyslibQuantumOptics.combField_sq`

Second-harmonic generation of a comb (instantaneous, analytic field): the square of a comb
field is a sum of lines of the comb with the same `frep` and offset `2 fceo`. Odd `n + m` come
from sum-frequency pairs `n ≠ m`.

```lean
theorem PhyslibQuantumOptics.combField_sq (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
  PhyslibQuantumOptics.combField frep fceo s a t ^ 2 =
    ∑ n ∈ s,
      ∑ m ∈ s,
        a n * a m *
          PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine frep (2 * fceo) (n + m)) t
```

### `PhyslibQuantumOptics.normSq_combField`

`|E|²` of a comb field is a sum of lines at `(n - m) frep`, with no offset.

```lean
theorem PhyslibQuantumOptics.normSq_combField (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
  ↑(Complex.normSq (PhyslibQuantumOptics.combField frep fceo s a t)) =
    ∑ n ∈ s,
      ∑ m ∈ s,
        a n * (starRingEnd ℂ) (a m) *
          PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine frep 0 (n - m)) t
```

### `PhyslibQuantumOptics.re_sq`

Square of the real field: `(re E)² = (re (E²) + |E|²) / 2`. An instantaneous `χ⁽²⁾`
response of the real field is the second-harmonic part `re (E²)` plus the difference-frequency
part `|E|²`.

```lean
theorem PhyslibQuantumOptics.re_sq (z : ℂ) : z.re ^ 2 = ((z ^ 2).re + Complex.normSq z) / 2
```

### `PhyslibQuantumOptics.combField_sub_time`

A delay `τ` multiplies each line amplitude by `exp(-2π i fₙ τ)` and leaves the line
frequencies unchanged.

```lean
theorem PhyslibQuantumOptics.combField_sub_time (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t τ : ℝ) :
  PhyslibQuantumOptics.combField frep fceo s a (t - τ) =
    PhyslibQuantumOptics.combField frep fceo s
      (fun n => a n * PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine frep fceo n) (-τ)) t
```
