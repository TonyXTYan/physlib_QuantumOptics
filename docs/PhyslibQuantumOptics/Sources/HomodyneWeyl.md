# Homodyne characteristic function from the squeezed wavefunction

Module `PhyslibQuantumOptics.Sources.HomodyneWeyl`, source [`PhyslibQuantumOptics/Sources/HomodyneWeyl.lean`](../../../PhyslibQuantumOptics/Sources/HomodyneWeyl.lean).

In the position representation, a Weyl operator translates both coordinates
and multiplies by the complex phase at the midpoint. Evaluating its overlap
with the state gives the same spectrum as the squeezed Gaussian sample.
The bridge to an analogue detector assumes that each pair of readings has
the Weyl characteristic function of the corresponding quadratures.

### `PhyslibQuantumOptics.Homodyne.weyl`

Midpoint form of the two-mode Weyl overlap. The amplitude here is real.
The frequencies t and s multiply positions, and u and v are translations.

```lean
def PhyslibQuantumOptics.Homodyne.weyl (r t s u v : ℝ) : ℂ
```

Definition:

```lean
def weyl (r t s u v : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ, (↑(psi r (x-u/2) (y-v/2) * psi r (x+u/2) (y+v/2)) : ℂ) *
    Complex.exp ((↑(t*x + s*y) : ℂ) * I)
```

### `PhyslibQuantumOptics.Homodyne.weyl_eq`

Weyl overlap at all four real arguments.

```lean
theorem PhyslibQuantumOptics.Homodyne.weyl_eq (r t s u v : ℝ) :
  PhyslibQuantumOptics.Homodyne.weyl r t s u v =
    ↑(Real.exp
        (-(PhyslibQuantumOptics.CV.A r * (t ^ 2 + s ^ 2) + 2 * PhyslibQuantumOptics.CV.B r * t * s +
              PhyslibQuantumOptics.CV.quad r u v) /
          4))
```

### `PhyslibQuantumOptics.Homodyne.weyl_spectrum`

The Gaussian sample reproduces the Weyl overlap at every pair of
homodyne phases. Each rotation has position coefficient cos and momentum
coefficient sin.

```lean
theorem PhyslibQuantumOptics.Homodyne.weyl_spectrum (r θ φ t s : ℝ) :
  PhyslibQuantumOptics.Homodyne.weyl r (t * Real.cos θ) (s * Real.cos φ) (t * Real.sin θ)
      (s * Real.sin φ) =
    PhyslibQuantumOptics.Homodyne.transform (PhyslibQuantumOptics.Homodyne.law r θ φ) t s
```

### `PhyslibQuantumOptics.Homodyne.Reads`

Ideal homodyne calibration, stated entirely in terms of the measured
law and the source amplitude.

```lean
def PhyslibQuantumOptics.Homodyne.Reads (r θ φ : ℝ) (ν : MeasureTheory.Measure (ℝ × ℝ)) : Prop
```

Definition:

```lean
def Reads (r θ φ : ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ t s, transform ν t s =
    weyl r (t*Real.cos θ) (s*Real.cos φ) (t*Real.sin θ) (s*Real.sin φ)
```

### `PhyslibQuantumOptics.Homodyne.reads_iff`

There is exactly one calibrated law and the explicit sample realises it.

```lean
theorem PhyslibQuantumOptics.Homodyne.reads_iff {r θ φ : ℝ} {ν : MeasureTheory.Measure (ℝ × ℝ)}
  [MeasureTheory.IsFiniteMeasure ν] :
  PhyslibQuantumOptics.Homodyne.Reads r θ φ ν ↔ ν = PhyslibQuantumOptics.Homodyne.law r θ φ
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure ν]`
