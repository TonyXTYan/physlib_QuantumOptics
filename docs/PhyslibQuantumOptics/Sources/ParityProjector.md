# Joint displaced-parity projections on the position wavefunction

Module `PhyslibQuantumOptics.Sources.ParityProjector`, source [`PhyslibQuantumOptics/Sources/ParityProjector.lean`](../../../PhyslibQuantumOptics/Sources/ParityProjector.lean).

A real displacement changes the centre of reflection. Each reflection
has two eigenvalues. The bits false and true denote even (+1) and
odd (−1) respectively. Project onto a pair of eigenspaces by averaging
over the two commuting reflections with the corresponding signs.

For a real wavefunction, the squared norm of this projection gives the
probability of that pair of bits. The formula `projected_mass` uses only
the normalisation and three reflection overlaps, including integrability
of each of the four terms. All integrals are over both complete axes.

### `PhyslibQuantumOptics.CV.Parity.sign`

Even gives +1 and odd gives −1.

```lean
def PhyslibQuantumOptics.CV.Parity.sign (i : Bool) : ℝ
```

Definition:

```lean
def sign (i : Bool) : ℝ := if i then -1 else 1
```

### `PhyslibQuantumOptics.CV.Parity.project`

Joint projection onto displaced parity eigenspaces at centres a and b.

```lean
def PhyslibQuantumOptics.CV.Parity.project (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ) : ℝ
```

Definition:

```lean
def project (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ) : ℝ :=
  (f x y + sign i * f (2*a-x) y + sign j * f x (2*b-y) +
    sign i * sign j * f (2*a-x) (2*b-y)) / 4
```

### `PhyslibQuantumOptics.CV.Parity.reflect_left`

```lean
theorem PhyslibQuantumOptics.CV.Parity.reflect_left (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ) :
  PhyslibQuantumOptics.CV.Parity.project f a b i j (2 * a - x) y =
    PhyslibQuantumOptics.CV.Parity.sign i * PhyslibQuantumOptics.CV.Parity.project f a b i j x y
```

### `PhyslibQuantumOptics.CV.Parity.reflect_right`

```lean
theorem PhyslibQuantumOptics.CV.Parity.reflect_right (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ) :
  PhyslibQuantumOptics.CV.Parity.project f a b i j x (2 * b - y) =
    PhyslibQuantumOptics.CV.Parity.sign j * PhyslibQuantumOptics.CV.Parity.project f a b i j x y
```

### `PhyslibQuantumOptics.CV.Parity.complete`

The four projections together recover the entire incident amplitude.

```lean
theorem PhyslibQuantumOptics.CV.Parity.complete (f : ℝ → ℝ → ℝ) (a b x y : ℝ) :
  ∑ u, ∑ v, PhyslibQuantumOptics.CV.Parity.project f a b u v x y = f x y
```

### `PhyslibQuantumOptics.CV.Parity.repeat_project`

A second measurement at the same centres retains exactly the first sector.

```lean
theorem PhyslibQuantumOptics.CV.Parity.repeat_project (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ)
  (k l : Bool) :
  PhyslibQuantumOptics.CV.Parity.project (PhyslibQuantumOptics.CV.Parity.project f a b i j) a b k l
      x y =
    if (k, l) = (i, j) then PhyslibQuantumOptics.CV.Parity.project f a b i j x y else 0
```

### `PhyslibQuantumOptics.CV.Parity.Mass`

A finite iterated integral on the whole position plane, with its value.

```lean
def PhyslibQuantumOptics.CV.Parity.Mass (g : ℝ → ℝ → ℝ) (m : ℝ) : Prop
```

Definition:

```lean
def Mass (g : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  ((∀ x, Integrable (g x)) ∧ Integrable (fun x => ∫ y, g x y)) ∧
    (∫ x, ∫ y, g x y) = m
```

### `PhyslibQuantumOptics.CV.Parity.projected_mass`

The probability of a joint parity result from the three reflection
overlaps of a normalised real state. The other three probabilities use
the same overlaps with different signs.

```lean
theorem PhyslibQuantumOptics.CV.Parity.projected_mass (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) {u v w : ℝ}
  (hn : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f x y) 1)
  (ha : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f (2 * a - x) y) u)
  (hb : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f x (2 * b - y)) v)
  (hab : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f (2 * a - x) (2 * b - y)) w) :
  PhyslibQuantumOptics.CV.Parity.Mass
    (fun x y => PhyslibQuantumOptics.CV.Parity.project f a b i j x y ^ 2)
    ((1 + PhyslibQuantumOptics.CV.Parity.sign i * u + PhyslibQuantumOptics.CV.Parity.sign j * v +
        PhyslibQuantumOptics.CV.Parity.sign i * PhyslibQuantumOptics.CV.Parity.sign j * w) /
      4)
```

Hypotheses:

- `hn : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f x y) 1`
- `ha : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f (2 * a - x) y) u`
- `hb : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f x (2 * b - y)) v`
- `hab : PhyslibQuantumOptics.CV.Parity.Mass (fun x y => f x y * f (2 * a - x) (2 * b - y)) w`
