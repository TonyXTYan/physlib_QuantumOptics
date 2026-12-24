# Line amplitudes of a pulse train (Poisson summation)

Module `PhyslibQuantumOptics.FrequencyComb.Poisson`, source [`PhyslibQuantumOptics/FrequencyComb/Poisson.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Poisson.lean).

Build a pulse train from one pulse `g`: pulse `m` is delayed by `m T` and its carrier is
advanced by the phase `m Δφ`, `Δφ = 2π f_ceo T`,

  `E t = ∑ₘ exp(2π i f_ceo m T) g (t - m T)`   (`pulseTrain g T f_ceo`).

Poisson summation turns this sum over pulses into a sum over comb lines,

  `E t = ∑ₙ (1/T) ĝ(fₙ) exp(2π i fₙ t)`,   `fₙ = n f_rep + f_ceo`, `f_rep = 1/T`,

with `ĝ ν = ∫ g t exp(-2π i ν t) dt` (Mathlib's `𝓕`). So the comb's envelope is the spectrum
of a single pulse, sampled at the lines and scaled by `f_rep`.

## Model (assumptions, all explicit)

* `0 < T`; `g` continuous.
* The single pulse is localised: `g =O(|t|^(-b))` at infinity for some `b > 1`.
* For the line expansion, the sampled spectrum is summable: `Summable (n ↦ ĝ(fₙ))`. This does
  not follow from the decay of `g`; it follows from `ĝ = O(|ν|^(-c))`, `c > 1`
  (`summable_fourier_combLine`), and so from a `C²` pulse with `g, g', g''` integrable
  (`summable_fourier_combLine_of_contDiff`).

## Results

* `pulseTrain_quasiPeriodic`: the train is quasi-periodic with phase step `2π f_ceo T`
  (no hypotheses on `g`).
* `fourier_scaledEnvelope`: the Fourier transform of the rescaled, offset-free pulse.
* `pulseTrain_eq_tsum_lines`: the line expansion above;
  `pulseTrain_eq_tsum_lines_of_contDiff`: the same for a `C²` pulse, no spectral hypothesis.
* `lineCoeff_pulseTrain`: the Fourier line amplitude of `Lines.lean` is `cₙ = (1/T) ĝ(fₙ)`
  (only continuity and decay of `g`), so the two descriptions of the comb agree;
  `continuous_pulseTrain`, `pulseTrain_hasSum_lines`.
* `pulseTrain_hasSum_norm_sq`: mean power `(1/T) ∫₀ᵀ |E|² = ∑ₙ |ĝ(fₙ)/T|²`.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.pulseTrain`

A pulse train built from one pulse `g`: pulse `m` sits at `m T` with carrier phase
`2π f_ceo m T = m Δφ`.

```lean
def PhyslibQuantumOptics.pulseTrain (g : ℝ → ℂ) (T fceo t : ℝ) : ℂ
```

Definition:

```lean
def pulseTrain (g : ℝ → ℂ) (T fceo t : ℝ) : ℂ :=
  ∑' m : ℤ, tone fceo (m * T) * g (t - m * T)
```

### `PhyslibQuantumOptics.pulseTrain_quasiPeriodic`

The pulse train is quasi-periodic with period `T` and phase step `2π f_ceo T`.

```lean
theorem PhyslibQuantumOptics.pulseTrain_quasiPeriodic (g : ℝ → ℂ) (T fceo : ℝ) :
  PhyslibQuantumOptics.QuasiPeriodic (PhyslibQuantumOptics.pulseTrain g T fceo) T
    (2 * Real.pi * fceo * T)
```

### `PhyslibQuantumOptics.tone_neg_freq`

```lean
theorem PhyslibQuantumOptics.tone_neg_freq (f s : ℝ) :
  PhyslibQuantumOptics.tone (-f) s = PhyslibQuantumOptics.tone f (-s)
```

### `PhyslibQuantumOptics.scaledEnvelope`

The pulse in units of `T`, with the offset tone removed: `x ↦ exp(-2π i f_ceo T x) g(T x)`.

```lean
def PhyslibQuantumOptics.scaledEnvelope (g : ℝ → ℂ) (T fceo x : ℝ) : ℂ
```

Definition:

```lean
def scaledEnvelope (g : ℝ → ℂ) (T fceo x : ℝ) : ℂ := tone (-fceo) (T * x) * g (T * x)
```

### `PhyslibQuantumOptics.fourier_scaledEnvelope`

`𝓕` of the rescaled, offset-free pulse is the pulse spectrum shifted by `f_ceo`:
`𝓕 H ν = (1/T) ĝ(ν/T + f_ceo)`.

```lean
theorem PhyslibQuantumOptics.fourier_scaledEnvelope (g : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (fceo ν : ℝ) :
  FourierTransform.fourier (PhyslibQuantumOptics.scaledEnvelope g T fceo) ν =
    (↑T)⁻¹ * FourierTransform.fourier g (ν * (1 / T) + fceo)
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumOptics.continuous_scaledEnvelope`

The rescaled, offset-free pulse is continuous when the pulse is.

```lean
theorem PhyslibQuantumOptics.continuous_scaledEnvelope {g : ℝ → ℂ} (hc : Continuous g) (T fceo : ℝ) :
  Continuous (PhyslibQuantumOptics.scaledEnvelope g T fceo)
```

Hypotheses:

- `hc : Continuous g`

### `PhyslibQuantumOptics.scaledEnvelope_isBigO`

The rescaled, offset-free pulse keeps the decay `O(|x|^(-b))` of the pulse.

```lean
theorem PhyslibQuantumOptics.scaledEnvelope_isBigO {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) :
  PhyslibQuantumOptics.scaledEnvelope g T fceo =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)
```

Hypotheses:

- `hT : 0 < T`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.tsum_scaledEnvelope`

Periodising the rescaled envelope gives back the train, up to the offset tone:
`∑ₘ H(t/T + m) = exp(-2π i f_ceo t) E t`.

```lean
theorem PhyslibQuantumOptics.tsum_scaledEnvelope (g : ℝ → ℂ) {T : ℝ} (hT : T ≠ 0) (fceo t : ℝ) :
  ∑' (n : ℤ), PhyslibQuantumOptics.scaledEnvelope g T fceo (t / T + ↑n) =
    PhyslibQuantumOptics.tone (-fceo) t * PhyslibQuantumOptics.pulseTrain g T fceo t
```

Hypotheses:

- `hT : T ≠ 0`

### `PhyslibQuantumOptics.pulseTrain_eq_tsum_lines`

**Comb line amplitudes (Poisson summation).** For a localised pulse `g` whose spectrum is
summable on the comb lines, the pulse train is the sum of its lines with amplitudes
`f_rep · ĝ(fₙ)`:
`∑ₘ exp(2π i f_ceo m T) g (t - m T) = ∑ₙ (1/T) ĝ(fₙ) exp(2π i fₙ t)`.

```lean
theorem PhyslibQuantumOptics.pulseTrain_eq_tsum_lines {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b))
  (hs : Summable fun n => FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n))
  (t : ℝ) :
  PhyslibQuantumOptics.pulseTrain g T fceo t =
    ∑' (n : ℤ),
      (↑T)⁻¹ * FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n) *
        PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine (1 / T) fceo n) t
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`
- `hs : Summable fun n => FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n)`

## Closing the two open links

1. *Summability of `ĝ(fₙ)` is not a consequence of `g = O(|t|^(-b))`.* A continuous, compactly
   supported pulse can have a periodisation whose Fourier series does not converge absolutely,
   and then `∑ₙ ĝ(fₙ)` diverges. So a condition on the spectrum (equivalently, on the smoothness
   of `g`) is needed. We prove the two natural ones:
   * `summable_fourier_combLine`: `ĝ = O(|ν|^(-c))`, `c > 1`, gives summability on any comb;
   * `fourier_isBigO_of_contDiff_two`: a `C²` pulse with `g, g', g''` integrable has
     `ĝ = O(|ν|^(-2))` (integration by parts twice).
   With the second, `pulseTrain_eq_tsum_lines_of_contDiff` has no spectral hypothesis left.
2. *Step 1's line amplitudes are step 2's.* `lineCoeff_pulseTrain`: for any continuous pulse with
   `g = O(|t|^(-b))`, `b > 1` (no summability needed), the Fourier coefficient of the train is
   `cₙ = f_rep · ĝ(fₙ)`. Consequences: the train is continuous (`continuous_pulseTrain`), the
   line expansion of `Lines.lean` applies to it (`pulseTrain_hasSum_lines`), and Parseval gives
   the mean power as `∑ₙ f_rep² |ĝ(fₙ)|²` (`pulseTrain_hasSum_norm_sq`).

### `PhyslibQuantumOptics.offsetFreq_two_pi_mul`

The offset frequency of the train `pulseTrain g T f_ceo` is `f_ceo`.

```lean
theorem PhyslibQuantumOptics.offsetFreq_two_pi_mul {T : ℝ} (hT : T ≠ 0) (fceo : ℝ) :
  PhyslibQuantumOptics.offsetFreq T (2 * Real.pi * fceo * T) = fceo
```

Hypotheses:

- `hT : T ≠ 0`

### `PhyslibQuantumOptics.isBigO_abs_combLine_rpow`

Along the integers, `|n/T + a|^(-c) = O(|n|^(-c))`.

```lean
theorem PhyslibQuantumOptics.isBigO_abs_combLine_rpow {T : ℝ} (hT : 0 < T) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
  (fun n => |PhyslibQuantumOptics.combLine (1 / T) a n| ^ (-c)) =O[Filter.cofinite] fun n =>
    |↑n| ^ (-c)
```

Hypotheses:

- `hT : 0 < T`
- `hc : 0 ≤ c`

### `PhyslibQuantumOptics.tendsto_combLine_cocompact`

The comb lines `fₙ = n/T + a` leave every compact set: `n ↦ fₙ` tends to `cocompact ℝ`.

```lean
theorem PhyslibQuantumOptics.tendsto_combLine_cocompact {T : ℝ} (hT : 0 < T) (a : ℝ) :
  Filter.Tendsto (fun n => PhyslibQuantumOptics.combLine (1 / T) a n) Filter.cofinite
    (Filter.cocompact ℝ)
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumOptics.summable_fourier_combLine`

**Link 1, spectral form.** If the pulse spectrum decays as `|ν|^(-c)` with `c > 1`, its
samples on any comb `fₙ = n/T + f_ceo` are summable.

```lean
theorem PhyslibQuantumOptics.summable_fourier_combLine {g : ℝ → ℂ} {T c : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : 1 < c) (hF : FourierTransform.fourier g =O[Filter.cocompact ℝ] fun x => |x| ^ (-c)) :
  Summable fun n => FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n)
```

Hypotheses:

- `hT : 0 < T`
- `hc : 1 < c`
- `hF : FourierTransform.fourier g =O[Filter.cocompact ℝ] fun x => |x| ^ (-c)`

### `PhyslibQuantumOptics.fourier_isBigO_of_contDiff_two`

A `C²` pulse with `g, g', g''` integrable has spectrum `ĝ = O(|ν|^(-2))`.

```lean
theorem PhyslibQuantumOptics.fourier_isBigO_of_contDiff_two {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
  (hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume) :
  FourierTransform.fourier g =O[Filter.cocompact ℝ] fun x => |x| ^ (-2)
```

Hypotheses:

- `hg : ContDiff ℝ 2 g`
- `hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume`

### `PhyslibQuantumOptics.summable_fourier_combLine_of_contDiff`

**Link 1, smoothness form.** A `C²` pulse with `g, g', g''` integrable has summable line
samples `ĝ(fₙ)` on any comb.

```lean
theorem PhyslibQuantumOptics.summable_fourier_combLine_of_contDiff {g : ℝ → ℂ} {T : ℝ} (fceo : ℝ)
  (hT : 0 < T) (hg : ContDiff ℝ 2 g)
  (hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume) :
  Summable fun n => FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n)
```

Hypotheses:

- `hT : 0 < T`
- `hg : ContDiff ℝ 2 g`
- `hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume`

### `PhyslibQuantumOptics.pulseTrain_eq_tsum_lines_of_contDiff`

**Comb line amplitudes, smooth pulse.** `pulseTrain_eq_tsum_lines` with the spectral
summability hypothesis replaced by smoothness of the pulse: `g` is `C²`, `g, g', g''` are
integrable and `g = O(|t|^(-b))`, `b > 1`.

```lean
theorem PhyslibQuantumOptics.pulseTrain_eq_tsum_lines_of_contDiff {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ)
  (hT : 0 < T) (hg : ContDiff ℝ 2 g)
  (hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume) (hb : 1 < b)
  (hdec : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) (t : ℝ) :
  PhyslibQuantumOptics.pulseTrain g T fceo t =
    ∑' (n : ℤ),
      (↑T)⁻¹ * FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n) *
        PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine (1 / T) fceo n) t
```

Hypotheses:

- `hT : 0 < T`
- `hg : ContDiff ℝ 2 g`
- `hint : ∀ k ≤ 2, MeasureTheory.Integrable (iteratedDeriv k g) MeasureTheory.volume`
- `hb : 1 < b`
- `hdec : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.scaledEnvelopeCM`

The rescaled envelope as a continuous map.

```lean
def PhyslibQuantumOptics.scaledEnvelopeCM {g : ℝ → ℂ} (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ)
```

Definition:

```lean
def scaledEnvelopeCM (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ) :=
  ⟨scaledEnvelope g T fceo, continuous_scaledEnvelope hc T fceo⟩
```

### `PhyslibQuantumOptics.summable_norm_restrict_scaledEnvelope`

Local uniform summability of the integer translates of the rescaled envelope.

```lean
theorem PhyslibQuantumOptics.summable_norm_restrict_scaledEnvelope {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ)
  (hT : 0 < T) (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b))
  (K : TopologicalSpace.Compacts ℝ) :
  Summable fun m =>
    ‖ContinuousMap.restrict (↑K)
        ((PhyslibQuantumOptics.scaledEnvelopeCM hc T fceo).comp (ContinuousMap.addRight ↑m))‖
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.periodisedEnvelope`

The periodised rescaled envelope, a continuous `1`-periodic function.

```lean
def PhyslibQuantumOptics.periodisedEnvelope {g : ℝ → ℂ} (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ)
```

Definition:

```lean
def periodisedEnvelope (hc : Continuous g) (T fceo : ℝ) : C(ℝ, ℂ) :=
  ∑' m : ℤ, (scaledEnvelopeCM hc T fceo).comp (ContinuousMap.addRight (m : ℝ))
```

### `PhyslibQuantumOptics.periodisedEnvelope_apply`

```lean
theorem PhyslibQuantumOptics.periodisedEnvelope_apply {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) (x : ℝ) :
  (PhyslibQuantumOptics.periodisedEnvelope hc T fceo) x =
    PhyslibQuantumOptics.tone (-fceo) (T * x) * PhyslibQuantumOptics.pulseTrain g T fceo (T * x)
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.continuous_pulseTrain`

**The pulse train is continuous** (for a continuous pulse with `g = O(|t|^(-b))`, `b > 1`):
`E t = exp(2π i f_ceo t) · P(t/T)` with `P` the periodised envelope.

```lean
theorem PhyslibQuantumOptics.continuous_pulseTrain {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) :
  Continuous (PhyslibQuantumOptics.pulseTrain g T fceo)
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.fourier_neg_mul_tone`

On the unit circle, `exp(-2π i n x) · exp(-2π i f_ceo T x) = exp(-2π i fₙ (T x))`.

```lean
theorem PhyslibQuantumOptics.fourier_neg_mul_tone {T : ℝ} (hT : T ≠ 0) (fceo x : ℝ) (n : ℤ) :
  (fourier (-n)) ↑x * PhyslibQuantumOptics.tone (-fceo) (T * x) =
    PhyslibQuantumOptics.tone (-PhyslibQuantumOptics.combLine (1 / T) fceo n) (T * x)
```

Hypotheses:

- `hT : T ≠ 0`

### `PhyslibQuantumOptics.lineCoeff_pulseTrain`

**Link 2: step 1's line amplitudes are step 2's.** For a continuous pulse with
`g = O(|t|^(-b))`, `b > 1`, the Fourier line amplitude of the train (`lineCoeff`, step 1) is the
sampled pulse spectrum times `f_rep` (step 2): `cₙ = (1/T) ĝ(fₙ)`, `fₙ = n/T + f_ceo`. No
summability is assumed.

```lean
theorem PhyslibQuantumOptics.lineCoeff_pulseTrain {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) (n : ℤ) :
  PhyslibQuantumOptics.lineCoeff (PhyslibQuantumOptics.pulseTrain g T fceo) T
      (2 * Real.pi * fceo * T) n =
    (↑T)⁻¹ * FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n)
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`

### `PhyslibQuantumOptics.pulseTrain_hasSum_lines`

**Step 1 applied to the train.** The pulse train is the sum of its comb lines with the
step-1 amplitudes, which by `lineCoeff_pulseTrain` are `f_rep ĝ(fₙ)`; summability comes from
`ĝ = O(|ν|^(-c))`, `c > 1`.

```lean
theorem PhyslibQuantumOptics.pulseTrain_hasSum_lines {g : ℝ → ℂ} {T b c : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) (hc1 : 1 < c)
  (hF : FourierTransform.fourier g =O[Filter.cocompact ℝ] fun x => |x| ^ (-c)) (t : ℝ) :
  HasSum
    (fun n =>
      (↑T)⁻¹ * FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n) *
        PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine (1 / T) fceo n) t)
    (PhyslibQuantumOptics.pulseTrain g T fceo t)
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`
- `hc1 : 1 < c`
- `hF : FourierTransform.fourier g =O[Filter.cocompact ℝ] fun x => |x| ^ (-c)`

### `PhyslibQuantumOptics.pulseTrain_hasSum_norm_sq`

**Mean power of a pulse train (Parseval).** For a continuous pulse with
`g = O(|t|^(-b))`, `b > 1`, the line powers `|f_rep ĝ(fₙ)|²` add up to the mean power
`(1/T) ∫₀ᵀ |E|²`. No condition on `ĝ` is needed.

```lean
theorem PhyslibQuantumOptics.pulseTrain_hasSum_norm_sq {g : ℝ → ℂ} {T b : ℝ} (fceo : ℝ) (hT : 0 < T)
  (hc : Continuous g) (hb : 1 < b) (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) :
  HasSum
    (fun n =>
      ‖(↑T)⁻¹ * FourierTransform.fourier g (PhyslibQuantumOptics.combLine (1 / T) fceo n)‖ ^ 2)
    (T⁻¹ * ∫ (t : ℝ) in 0..T, ‖PhyslibQuantumOptics.pulseTrain g T fceo t‖ ^ 2)
```

Hypotheses:

- `hT : 0 < T`
- `hc : Continuous g`
- `hb : 1 < b`
- `hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)`
