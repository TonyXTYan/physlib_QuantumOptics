# Joint quadrature law in two-mode squeezing

Module `PhyslibQuantumOptics.Sources.HomodynePair`, source [`PhyslibQuantumOptics/Sources/HomodynePair.lean`](../../../PhyslibQuantumOptics/Sources/HomodynePair.lean).

The four vacuum coordinates are independent, normal with variance 1/2.
The real squeeze mixes positions with a positive sign and momenta with
a negative sign. Each homodyne station rotates its own pair locally.

`spectrum` computes the joint characteristic function at all frequencies.
`law_unique` identifies any pair law with that spectrum. One common
probability space therefore suffices for all local oscillator phases.

### `PhyslibQuantumOptics.Homodyne.Sample`

Vacuum positions followed by vacuum momenta.

```lean
abbrev PhyslibQuantumOptics.Homodyne.Sample : Type
```

Definition:

```lean
abbrev Sample := (ℝ × ℝ) × (ℝ × ℝ)
```

### `PhyslibQuantumOptics.Homodyne.vacuum`

One real coordinate of the vacuum.

```lean
def PhyslibQuantumOptics.Homodyne.vacuum : MeasureTheory.Measure ℝ
```

Definition:

```lean
def vacuum : Measure ℝ := gaussianReal 0 (1/2)
```

### `PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureRealVacuum`

```lean
instance PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureRealVacuum :
  MeasureTheory.IsProbabilityMeasure PhyslibQuantumOptics.Homodyne.vacuum
```

### `PhyslibQuantumOptics.Homodyne.source`

Draw once before the choice of phases.

```lean
def PhyslibQuantumOptics.Homodyne.source : MeasureTheory.Measure PhyslibQuantumOptics.Homodyne.Sample
```

Definition:

```lean
def source : Measure Sample := (vacuum.prod vacuum).prod (vacuum.prod vacuum)
```

### `PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureSampleSource`

```lean
instance PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureSampleSource :
  MeasureTheory.IsProbabilityMeasure PhyslibQuantumOptics.Homodyne.source
```

### `PhyslibQuantumOptics.Homodyne.left`

The left position and momentum after squeezing, rotated through θ.

```lean
def PhyslibQuantumOptics.Homodyne.left (r θ : ℝ) (z : PhyslibQuantumOptics.Homodyne.Sample) : ℝ
```

Definition:

```lean
def left (r θ : ℝ) (z : Sample) : ℝ :=
  Real.cos θ * (Real.cosh r * z.1.1 + Real.sinh r * z.1.2) +
  Real.sin θ * (Real.cosh r * z.2.1 - Real.sinh r * z.2.2)
```

### `PhyslibQuantumOptics.Homodyne.right`

The right station reads only its own mode at phase φ.

```lean
def PhyslibQuantumOptics.Homodyne.right (r φ : ℝ) (z : PhyslibQuantumOptics.Homodyne.Sample) : ℝ
```

Definition:

```lean
def right (r φ : ℝ) (z : Sample) : ℝ :=
  Real.cos φ * (Real.cosh r * z.1.2 + Real.sinh r * z.1.1) +
  Real.sin φ * (Real.cosh r * z.2.2 - Real.sinh r * z.2.1)
```

### `PhyslibQuantumOptics.Homodyne.left_measurable`

```lean
theorem PhyslibQuantumOptics.Homodyne.left_measurable (r θ : ℝ) :
  Measurable (PhyslibQuantumOptics.Homodyne.left r θ)
```

### `PhyslibQuantumOptics.Homodyne.right_measurable`

```lean
theorem PhyslibQuantumOptics.Homodyne.right_measurable (r φ : ℝ) :
  Measurable (PhyslibQuantumOptics.Homodyne.right r φ)
```

### `PhyslibQuantumOptics.Homodyne.law`

Joint probability law of the two analogue readings.

```lean
def PhyslibQuantumOptics.Homodyne.law (r θ φ : ℝ) : MeasureTheory.Measure (ℝ × ℝ)
```

Definition:

```lean
def law (r θ φ : ℝ) : Measure (ℝ × ℝ) :=
  source.map fun z => (left r θ z, right r φ z)
```

### `PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureProdRealLaw`

```lean
instance PhyslibQuantumOptics.Homodyne.instIsProbabilityMeasureProdRealLaw (r θ φ : ℝ) :
  MeasureTheory.IsProbabilityMeasure (PhyslibQuantumOptics.Homodyne.law r θ φ)
```

### `PhyslibQuantumOptics.Homodyne.transform`

Two real frequencies in the characteristic function.

```lean
def PhyslibQuantumOptics.Homodyne.transform (ν : MeasureTheory.Measure (ℝ × ℝ)) (t s : ℝ) : ℂ
```

Definition:

```lean
def transform (ν : Measure (ℝ × ℝ)) (t s : ℝ) : ℂ :=
  ∫ z, Complex.exp ((↑(t*z.1 + s*z.2) : ℂ) * Complex.I) ∂ν
```

### `PhyslibQuantumOptics.Homodyne.spectrum`

The covariance term has the sum of the phases, including its sign.

```lean
theorem PhyslibQuantumOptics.Homodyne.spectrum (r θ φ t s : ℝ) :
  PhyslibQuantumOptics.Homodyne.transform (PhyslibQuantumOptics.Homodyne.law r θ φ) t s =
    ↑(Real.exp
        (-(PhyslibQuantumOptics.CV.A r * (t ^ 2 + s ^ 2) +
              2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) * t * s) /
          4))
```

### `PhyslibQuantumOptics.Homodyne.law_unique`

A measured joint law with the predicted spectrum equals the law of
the two local functions of a setting-independent sample.

```lean
theorem PhyslibQuantumOptics.Homodyne.law_unique {r θ φ : ℝ} {ν : MeasureTheory.Measure (ℝ × ℝ)}
  [MeasureTheory.IsFiniteMeasure ν]
  (h :
    ∀ (t s : ℝ),
      PhyslibQuantumOptics.Homodyne.transform ν t s =
        ↑(Real.exp
            (-(PhyslibQuantumOptics.CV.A r * (t ^ 2 + s ^ 2) +
                  2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) * t * s) /
              4))) :
  ν = PhyslibQuantumOptics.Homodyne.law r θ φ
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure ν]`
- `h : ∀ (t s : ℝ), PhyslibQuantumOptics.Homodyne.transform ν t s = ↑(Real.exp (-(PhyslibQuantumOptics.CV.A r * (t ^ 2 + s ^ 2) + 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) * t * s) / 4))`
