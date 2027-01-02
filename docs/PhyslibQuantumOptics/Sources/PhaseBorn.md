# Born probabilities for displaced parity in phase space

Module `PhyslibQuantumOptics.Sources.PhaseBorn`, source [`PhyslibQuantumOptics/Sources/PhaseBorn.lean`](../../../PhyslibQuantumOptics/Sources/PhaseBorn.lean).

The local even and odd projectors apply to complex amplitudes on the
position plane. They commute across stations and each is idempotent.
Their expectation in the squeezed state combines the three Gaussian
overlaps. Changing variables in the reflected terms identifies that
expectation with the integrated squared norm of the projected state.
The two derivations use the whole plane, including zero displacement
and zero squeezing.

### `PhyslibQuantumOptics.CV.Phase.first`

The first station projects onto the signed eigenspace of the
reflection twisted by the local momentum displacement.

```lean
def PhyslibQuantumOptics.CV.Phase.first (a : ℂ) (i : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ
```

Definition:

```lean
def first (a : ℂ) (i : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (f x y + sign i * kick a x * f (2*a.re-x) y) / 2
```

### `PhyslibQuantumOptics.CV.Phase.second`

The corresponding operation on the second coordinate.

```lean
def PhyslibQuantumOptics.CV.Phase.second (b : ℂ) (j : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ
```

Definition:

```lean
def second (b : ℂ) (j : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (f x y + sign j * kick b y * f x (2*b.re-y)) / 2
```

### `PhyslibQuantumOptics.CV.Phase.commute`

```lean
theorem PhyslibQuantumOptics.CV.Phase.commute (f : ℝ → ℝ → ℂ) (a b : ℂ) (i j : Bool) :
  PhyslibQuantumOptics.CV.Phase.first a i (PhyslibQuantumOptics.CV.Phase.second b j f) =
    PhyslibQuantumOptics.CV.Phase.second b j (PhyslibQuantumOptics.CV.Phase.first a i f)
```

### `PhyslibQuantumOptics.CV.Phase.first_idempotent`

```lean
theorem PhyslibQuantumOptics.CV.Phase.first_idempotent (f : ℝ → ℝ → ℂ) (a : ℂ) (i : Bool) :
  PhyslibQuantumOptics.CV.Phase.first a i (PhyslibQuantumOptics.CV.Phase.first a i f) =
    PhyslibQuantumOptics.CV.Phase.first a i f
```

### `PhyslibQuantumOptics.CV.Phase.second_idempotent`

```lean
theorem PhyslibQuantumOptics.CV.Phase.second_idempotent (f : ℝ → ℝ → ℂ) (b : ℂ) (j : Bool) :
  PhyslibQuantumOptics.CV.Phase.second b j (PhyslibQuantumOptics.CV.Phase.second b j f) =
    PhyslibQuantumOptics.CV.Phase.second b j f
```

### `PhyslibQuantumOptics.CV.Phase.project`

Amplitude of the sector selected by the pair of parity results.

```lean
def PhyslibQuantumOptics.CV.Phase.project (f : ℝ → ℝ → ℂ) (a b : ℂ) (i j : Bool) (x y : ℝ) : ℂ
```

Definition:

```lean
def project (f : ℝ → ℝ → ℂ) (a b : ℂ) (i j : Bool) := first a i (second b j f)
```

### `PhyslibQuantumOptics.CV.Phase.wave`

The real squeezed amplitude regarded as a complex wavefunction.

```lean
def PhyslibQuantumOptics.CV.Phase.wave (r x y : ℝ) : ℂ
```

Definition:

```lean
def wave (r x y : ℝ) : ℂ := psi r x y
```

### `PhyslibQuantumOptics.CV.Phase.born_cell`

Each table entry is the expectation of the two commuting projectors.

```lean
theorem PhyslibQuantumOptics.CV.Phase.born_cell (r : ℝ) (u v : Bool → ℂ) (x y i j : Bool) :
  ∫ (s : ℝ) (t : ℝ),
      (starRingEnd ℂ) (PhyslibQuantumOptics.CV.Phase.wave r s t) *
        PhyslibQuantumOptics.CV.Phase.project (PhyslibQuantumOptics.CV.Phase.wave r) (u x) (v y) i j
          s t =
    ↑(PhyslibQuantumOptics.CV.Phase.table r u v x y i j)
```

### `PhyslibQuantumOptics.CV.Phase.born_integrable`

The squared norm is integrable for all finite centres and both bits.

```lean
theorem PhyslibQuantumOptics.CV.Phase.born_integrable (r : ℝ) (a b : ℂ) (i j : Bool) :
  MeasureTheory.Integrable
    (fun z =>
      ‖PhyslibQuantumOptics.CV.Phase.project (PhyslibQuantumOptics.CV.Phase.wave r) a b i j z.1
            z.2‖ ^
        2)
    (MeasureTheory.volume.prod MeasureTheory.volume)
```

### `PhyslibQuantumOptics.CV.Phase.born_norm`

Equivalently, each recorded probability is the squared norm of
the projected pair. This includes both odd results and the vacuum sector.

```lean
theorem PhyslibQuantumOptics.CV.Phase.born_norm (r : ℝ) (u v : Bool → ℂ) (x y i j : Bool) :
  ∫ (s : ℝ) (t : ℝ),
      ‖PhyslibQuantumOptics.CV.Phase.project (PhyslibQuantumOptics.CV.Phase.wave r) (u x) (v y) i j
            s t‖ ^
        2 =
    PhyslibQuantumOptics.CV.Phase.table r u v x y i j
```
