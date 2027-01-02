# The fluorescence dip with loss, background and finite timing resolution

Module `PhyslibQuantumOptics.Sources.FluorescenceReadout`, source [`PhyslibQuantumOptics/Sources/FluorescenceReadout.lean`](../../../PhyslibQuantumOptics/Sources/FluorescenceReadout.lean).

## Overview

A splitter feeds two counters. For counter A, `ηA` is the probability that an
emitted photon reaches A and is detected there, and `bA` is the background rate.
There are four contributions to the pair density, according to which clicks
come from the atom. Dividing by the product of the singles gives a particularly
simple law. The contrast is multiplied by the product of the two signal fractions.

The nominal zero-delay measurement averages the correlation at true lags
`|t|`, with a probability law μ for the signed delay error. Its second moment
includes systematic offset. Neither Gaussian timing errors nor bounded support
are required.

## Key results

* `Counters.value_eq` reduces the four pair terms to one contrast.
* `Counters.readout_zero_iff` characterises a perfectly dark dip.
* `Counters.readout_bounds` bounds the dip from just the second moment.
* `example_readout` gives a worked example at drive equal to linewidth.

## Hypotheses

Use stationary photon-counting regression as in `Fluorescence`, independent
routing and loss for different photons, uncorrelated stationary backgrounds
in the two arms independent of the source, and a time-independent averaging
law. These are assumptions about first and second moments. There is no
dead time, saturation or cross-talk. The timing law describes the effective
pair response, including any bin width. It acts on the pair density and
leaves the constant singles unchanged.

### `PhyslibQuantumOptics.Fluorescence.Counters`

Two counters fed by the same splitter. The two positive efficiencies
include routing, optical throughput and detection.

```lean
structure PhyslibQuantumOptics.Fluorescence.Counters : Type
```

Definition:

```lean
structure Counters where
  /-- Net single-photon detection probability in arm A. -/
  ηA : ℝ
  /-- Net single-photon detection probability in arm B. -/
  ηB : ℝ
  /-- Uncorrelated background rate in arm A. -/
  bA : ℝ
  /-- Uncorrelated background rate in arm B. -/
  bB : ℝ
  ηA_pos : 0 < ηA
  ηB_pos : 0 < ηB
  total_le : ηA + ηB ≤ 1
  bA_nonneg : 0 ≤ bA
  bB_nonneg : 0 ≤ bB
```

### `PhyslibQuantumOptics.Fluorescence.Counters.contrast`

Product of the signal fractions at emitted intensity `I`.

```lean
def PhyslibQuantumOptics.Fluorescence.Counters.contrast (D : PhyslibQuantumOptics.Fluorescence.Counters)
  (I : ℝ) : ℝ
```

Definition:

```lean
def Counters.contrast (D : Counters) (I : ℝ) : ℝ :=
  D.ηA * I / (D.ηA * I + D.bA) * (D.ηB * I / (D.ηB * I + D.bB))
```

### `PhyslibQuantumOptics.Fluorescence.Counters.value`

Normalised coincidence from an emitted intensity `I` and a normally
ordered pair density `J` at one delay.

```lean
def PhyslibQuantumOptics.Fluorescence.Counters.value (D : PhyslibQuantumOptics.Fluorescence.Counters)
  (I J : ℝ) : ℝ
```

Definition:

```lean
def Counters.value (D : Counters) (I J : ℝ) : ℝ :=
  (D.ηA * D.ηB * J + D.ηA * I * D.bB + D.ηB * I * D.bA + D.bA * D.bB) /
    ((D.ηA * I + D.bA) * (D.ηB * I + D.bB))
```

### `PhyslibQuantumOptics.Fluorescence.Counters.readout`

The reported zero-delay correlation, averaged with a signed timing law.

```lean
def PhyslibQuantumOptics.Fluorescence.Counters.readout (D : PhyslibQuantumOptics.Fluorescence.Counters)
  (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State)
  (E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State)
  (μ : MeasureTheory.Measure ℝ) : ℝ
```

Definition:

```lean
def Counters.readout (D : Counters) (Γ : ℝ) (ρ : State) (E : ℝ → State → State)
    (μ : Measure ℝ) : ℝ :=
  ∫ t, D.value (rate Γ ρ) (jump Γ (E |t| (jump Γ ρ))).trace.re ∂μ
```

### `PhyslibQuantumOptics.Fluorescence.Counters.contrast_pos`

Both arms retain some signal whenever the atom emits.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.contrast_pos {I : ℝ}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hI : 0 < I) : 0 < D.contrast I
```

Hypotheses:

- `hI : 0 < I`

### `PhyslibQuantumOptics.Fluorescence.Counters.contrast_le_one`

Filtering and background cannot give contrast greater than one.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.contrast_le_one {I : ℝ}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hI : 0 < I) : D.contrast I ≤ 1
```

Hypotheses:

- `hI : 0 < I`

### `PhyslibQuantumOptics.Fluorescence.Counters.contrast_eq_one_iff`

With positive signal, a background in either arm strictly reduces contrast.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.contrast_eq_one_iff {I : ℝ}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hI : 0 < I) :
  D.contrast I = 1 ↔ D.bA = 0 ∧ D.bB = 0
```

Hypotheses:

- `hI : 0 < I`

### `PhyslibQuantumOptics.Fluorescence.Counters.value_eq`

The uncorrelated terms dilute the depth by the product of the two
signal fractions. The two efficiencies need not agree.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.value_eq {I : ℝ}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hI : 0 < I) (J : ℝ) :
  D.value I J = 1 - D.contrast I + D.contrast I * (J / I ^ 2)
```

Hypotheses:

- `hI : 0 < I`

### `PhyslibQuantumOptics.Fluorescence.Counters.value_loss_only`

Constant loss alone cancels for independent detections of distinct photons.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.value_loss_only {I : ℝ}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hI : 0 < I) (ha : D.bA = 0) (hb : D.bB = 0)
  (J : ℝ) : D.value I J = J / I ^ 2
```

Hypotheses:

- `hI : 0 < I`
- `ha : D.bA = 0`
- `hb : D.bB = 0`

### `PhyslibQuantumOptics.Fluorescence.Counters.readout_eq`

Timing errors act on the ideal correlation before background dilution.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.readout_eq {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hΓ : 0 < Γ)
  (hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ)
  (h :
    ∀ (t : ℝ),
      PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t)
  (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ] :
  D.readout Γ ρ E μ =
    1 - D.contrast (PhyslibQuantumOptics.Fluorescence.rate Γ ρ) +
      D.contrast (PhyslibQuantumOptics.Fluorescence.rate Γ ρ) *
        ∫ (t : ℝ), PhyslibQuantumOptics.Fluorescence.curve Γ Ω |t| ∂μ
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ`
- `h : ∀ (t : ℝ), PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t`
- `[MeasureTheory.IsProbabilityMeasure μ]`

### `PhyslibQuantumOptics.Fluorescence.Counters.readout_zero_iff`

The dip remains exactly zero precisely with no background and no
timing displacement. Constant detection loss is immaterial.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.readout_zero_iff {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hΓ : 0 < Γ)
  (hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ)
  (h :
    ∀ (t : ℝ),
      PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t =
        PhyslibQuantumOptics.Fluorescence.curve Γ Ω t) :
  D.readout Γ ρ E μ = 0 ↔ D.bA = 0 ∧ D.bB = 0 ∧ ∀ᵐ (t : ℝ) ∂μ, t = 0
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hΓ : 0 < Γ`
- `hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ`
- `h : ∀ (t : ℝ), PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t`

### `PhyslibQuantumOptics.Fluorescence.Counters.readout_bounds`

A bound using only the second moment of the signed delay error.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Counters.readout_bounds {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
  (D : PhyslibQuantumOptics.Fluorescence.Counters) (hΓ : 0 < Γ)
  (hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ)
  (h :
    ∀ (t : ℝ),
      PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t)
  (hm : MeasureTheory.Integrable (fun t => t ^ 2) μ) :
  1 - D.contrast (PhyslibQuantumOptics.Fluorescence.rate Γ ρ) ≤ D.readout Γ ρ E μ ∧
    D.readout Γ ρ E μ ≤
      1 - D.contrast (PhyslibQuantumOptics.Fluorescence.rate Γ ρ) +
        D.contrast (PhyslibQuantumOptics.Fluorescence.rate Γ ρ) *
          (((Γ ^ 2 + 2 * Ω ^ 2) * ∫ (t : ℝ), t ^ 2 ∂μ) / 4)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hΓ : 0 < Γ`
- `hI : 0 < PhyslibQuantumOptics.Fluorescence.rate Γ ρ`
- `h : ∀ (t : ℝ), PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t`
- `hm : MeasureTheory.Integrable (fun t => t ^ 2) μ`

### `PhyslibQuantumOptics.Fluorescence.exampleCounters`

Two arms with 40% net efficiency each and background rate 1/30
in units of the linewidth.

```lean
def PhyslibQuantumOptics.Fluorescence.exampleCounters : PhyslibQuantumOptics.Fluorescence.Counters
```

Definition:

```lean
def exampleCounters : Counters :=
  ⟨2 / 5, 2 / 5, 1 / 30, 1 / 30, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
```

### `PhyslibQuantumOptics.Fluorescence.example_readout`

With Γ = Ω = 1, stationary intensity 1/3 and root mean square timing
error at most 1/5, the measured correlation is between 0.36 and 0.3792.

```lean
theorem PhyslibQuantumOptics.Fluorescence.example_readout {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
  (hI : PhyslibQuantumOptics.Fluorescence.rate 1 ρ = 1 / 3)
  (h :
    ∀ (t : ℝ),
      PhyslibQuantumOptics.Fluorescence.g2 1 ρ E t = PhyslibQuantumOptics.Fluorescence.curve 1 1 t)
  (hm : MeasureTheory.Integrable (fun t => t ^ 2) μ) (hb : ∫ (t : ℝ), t ^ 2 ∂μ ≤ 1 / 25) :
  9 / 25 ≤ PhyslibQuantumOptics.Fluorescence.exampleCounters.readout 1 ρ E μ ∧
    PhyslibQuantumOptics.Fluorescence.exampleCounters.readout 1 ρ E μ ≤ 237 / 625
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hI : PhyslibQuantumOptics.Fluorescence.rate 1 ρ = 1 / 3`
- `h : ∀ (t : ℝ), PhyslibQuantumOptics.Fluorescence.g2 1 ρ E t = PhyslibQuantumOptics.Fluorescence.curve 1 1 t`
- `hm : MeasureTheory.Integrable (fun t => t ^ 2) μ`
- `hb : ∫ (t : ℝ), t ^ 2 ∂μ ≤ 1 / 25`
