# Comb lines from a pulse train (Fourier series)

Module `PhyslibQuantumOptics.FrequencyComb.Lines`, source [`PhyslibQuantumOptics/FrequencyComb/Lines.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Lines.lean).

A mode-locked pulse train repeats every `T = 1/f_rep` up to a carrier-envelope phase step `Δφ`:
`E (t + T) = exp(i Δφ) E t` (`QuasiPeriodic E T Δφ`). Removing the offset tone
`exp(2π i f_ceo t)` with `f_ceo = Δφ / (2π T)` leaves a `T`-periodic function, whose Fourier
series is the comb: `E t = ∑ₙ cₙ exp(2π i fₙ t)`, `fₙ = n f_rep + f_ceo`.

## Model (assumptions, all explicit)

* `QuasiPeriodic E T Δφ` with `0 < T`.
* For the pointwise line expansion: `E` continuous and the line amplitudes `cₙ` summable
  (`Summable (lineCoeff E T Δφ)`). This is a hypothesis on the pulse, not a consequence of
  quasi-periodicity; it holds e.g. for smooth pulses.
* For Parseval: only finite energy per period, `MemLp E 2` on `(0, T]`.

## Results

* `lineCoeff_eq_fourierCoeffOn`: the line amplitude `cₙ = (1/T) ∫₀ᵀ exp(-2π i fₙ t) E t dt` is
  the `n`-th Fourier coefficient of the offset-free envelope.
* `QuasiPeriodic.hasSum_lines`: `E t = ∑ₙ cₙ exp(2π i fₙ t)` for every `t`, with
  `fₙ = combLine (1/T) f_ceo n`.
* `QuasiPeriodic.hasSum_lineCoeff_sq` (Parseval): `∑ₙ |cₙ|² = (1/T) ∫₀ᵀ |E|²`, the mean power
  is the sum of the line powers.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.offsetFreq`

Offset frequency of a train with period `T` and phase step `Δφ`: `f_ceo = Δφ / (2π T)`.

```lean
def PhyslibQuantumOptics.offsetFreq (T Δφ : ℝ) : ℝ
```

Definition:

```lean
def offsetFreq (T Δφ : ℝ) : ℝ := Δφ / (2 * π * T)
```

### `PhyslibQuantumOptics.lineCoeff`

Amplitude of comb line `n`: `cₙ = (1/T) ∫₀ᵀ exp(-2π i fₙ t) E t dt` with
`fₙ = n/T + f_ceo`.

```lean
def PhyslibQuantumOptics.lineCoeff (E : ℝ → ℂ) (T Δφ : ℝ) (n : ℤ) : ℂ
```

Definition:

```lean
def lineCoeff (E : ℝ → ℂ) (T Δφ : ℝ) (n : ℤ) : ℂ :=
  (1 / T : ℝ) • ∫ t in (0 : ℝ)..T, tone (-combLine (1 / T) (offsetFreq T Δφ) n) t * E t
```

### `PhyslibQuantumOptics.continuous_tone`

```lean
theorem PhyslibQuantumOptics.continuous_tone (f : ℝ) : Continuous (PhyslibQuantumOptics.tone f)
```

### `PhyslibQuantumOptics.tone_combLine_eq`

The line frequency splits as `exp(2π i fₙ t) = exp(2π i f_ceo t) · exp(2π i n t / T)`.

```lean
theorem PhyslibQuantumOptics.tone_combLine_eq (T fceo t : ℝ) (n : ℤ) :
  PhyslibQuantumOptics.tone (PhyslibQuantumOptics.combLine (1 / T) fceo n) t =
    PhyslibQuantumOptics.tone fceo t * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑t / ↑T)
```

### `PhyslibQuantumOptics.tone_neg_combLine`

`exp(-2π i fₙ t) = exp(2π i (-n) t / T) · exp(-2π i f_ceo t)`.

```lean
theorem PhyslibQuantumOptics.tone_neg_combLine (T fceo t : ℝ) (n : ℤ) :
  PhyslibQuantumOptics.tone (-PhyslibQuantumOptics.combLine (1 / T) fceo n) t =
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑t / ↑T) * PhyslibQuantumOptics.tone (-fceo) t
```

### `PhyslibQuantumOptics.lineCoeff_eq_fourierCoeffOn`

`cₙ` is the `n`-th Fourier coefficient on `(0, T]` of `exp(-2π i f_ceo t) E t`.

```lean
theorem PhyslibQuantumOptics.lineCoeff_eq_fourierCoeffOn (E : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (Δφ : ℝ) (n : ℤ) :
  PhyslibQuantumOptics.lineCoeff E T Δφ n =
    fourierCoeffOn hT
      (fun t => PhyslibQuantumOptics.tone (-PhyslibQuantumOptics.offsetFreq T Δφ) t * E t) n
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumOptics.QuasiPeriodic.envelope`

The offset-free envelope `exp(-2π i f_ceo t) E t` as a continuous function on `ℝ/Tℤ`.

```lean
def PhyslibQuantumOptics.QuasiPeriodic.envelope {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) (hT : T ≠ 0) (hc : Continuous E) :
  C(AddCircle T, ℂ)
```

Definition:

```lean
def envelope (hE : QuasiPeriodic E T Δφ) (hT : T ≠ 0) (hc : Continuous E) :
    C(AddCircle T, ℂ) :=
  ⟨(hE.mul_tone_periodic hT).lift,
    continuous_coinduced_dom.mpr ((continuous_tone _).mul hc)⟩
```

### `PhyslibQuantumOptics.QuasiPeriodic.envelope_coe`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.envelope_coe {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) (hT : T ≠ 0) (hc : Continuous E) (t : ℝ) :
  (hE.envelope hT hc) ↑t = PhyslibQuantumOptics.tone (-PhyslibQuantumOptics.offsetFreq T Δφ) t * E t
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hT : T ≠ 0`
- `hc : Continuous E`

### `PhyslibQuantumOptics.QuasiPeriodic.fourierCoeff_envelope`

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.fourierCoeff_envelope {E : ℝ → ℂ} {T Δφ : ℝ} [hT : Fact (0 < T)]
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) (hc : Continuous E) (n : ℤ) :
  fourierCoeff (⇑(hE.envelope ⋯ hc)) n = PhyslibQuantumOptics.lineCoeff E T Δφ n
```

Hypotheses:

- `[Fact (0 < T)]`
- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hc : Continuous E`

### `PhyslibQuantumOptics.QuasiPeriodic.hasSum_lines`

**Comb lines.** A continuous pulse train with summable line amplitudes is the sum of its
comb lines: `E t = ∑ₙ cₙ exp(2π i (n f_rep + f_ceo) t)`, `f_rep = 1/T`,
`f_ceo = Δφ / (2π T)`.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.hasSum_lines {E : ℝ → ℂ} {T Δφ : ℝ}
  (hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ) (hT : 0 < T) (hc : Continuous E)
  (hs : Summable (PhyslibQuantumOptics.lineCoeff E T Δφ)) (t : ℝ) :
  HasSum
    (fun n =>
      PhyslibQuantumOptics.lineCoeff E T Δφ n *
        PhyslibQuantumOptics.tone
          (PhyslibQuantumOptics.combLine (1 / T) (PhyslibQuantumOptics.offsetFreq T Δφ) n) t)
    (E t)
```

Hypotheses:

- `hE : PhyslibQuantumOptics.QuasiPeriodic E T Δφ`
- `hT : 0 < T`
- `hc : Continuous E`
- `hs : Summable (PhyslibQuantumOptics.lineCoeff E T Δφ)`

### `PhyslibQuantumOptics.QuasiPeriodic.hasSum_lineCoeff_sq`

**Parseval for a comb.** With finite energy per period, the line powers add up to the mean
power: `∑ₙ |cₙ|² = (1/T) ∫₀ᵀ |E t|² dt`.

```lean
theorem PhyslibQuantumOptics.QuasiPeriodic.hasSum_lineCoeff_sq {E : ℝ → ℂ} {T Δφ : ℝ} (hT : 0 < T)
  (hL2 : MeasureTheory.MemLp E 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))) :
  HasSum (fun n => ‖PhyslibQuantumOptics.lineCoeff E T Δφ n‖ ^ 2)
    (T⁻¹ * ∫ (t : ℝ) in 0..T, ‖E t‖ ^ 2)
```

Hypotheses:

- `hT : 0 < T`
- `hL2 : MeasureTheory.MemLp E 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T))`
