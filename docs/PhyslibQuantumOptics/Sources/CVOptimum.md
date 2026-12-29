# Supremum of the real-displacement parity experiment

Module `PhyslibQuantumOptics.Sources.CVOptimum`, source [`PhyslibQuantumOptics/Sources/CVOptimum.lean`](../../../PhyslibQuantumOptics/Sources/CVOptimum.lean).

Represent the exponent by a squared length in the squeezed position
plane. For distinct settings on both arms the four vectors form a
non-degenerate parallelogram. The triangle inequality for the fourth
length is then strict. Increasing the squeezing while shrinking the
displacements makes the limiting collinear configuration accessible.
The supremum covers all four CHSH sign conventions and their negatives.

### `PhyslibQuantumOptics.CV.Parity.leg`

Squeezed position coordinates represented by a vector in the plane.

```lean
def PhyslibQuantumOptics.CV.Parity.leg (r a b : ℝ) : ℂ
```

Definition:

```lean
def leg (r a b : ℝ) : ℂ :=
  ⟨cosh r * a - sinh r * b, cosh r * b - sinh r * a⟩
```

### `PhyslibQuantumOptics.CV.Parity.leg_eq`

```lean
theorem PhyslibQuantumOptics.CV.Parity.leg_eq (r a b : ℝ) :
  PhyslibQuantumOptics.CV.joint r a b = Real.exp (-‖PhyslibQuantumOptics.CV.Parity.leg r a b‖ ^ 2)
```

### `PhyslibQuantumOptics.CV.Parity.strict_length`

```lean
theorem PhyslibQuantumOptics.CV.Parity.strict_length (r a b c d : ℝ) (ha : a ≠ c) (hb : b ≠ d) :
  ‖PhyslibQuantumOptics.CV.Parity.leg r c d‖ <
    ‖PhyslibQuantumOptics.CV.Parity.leg r a b‖ + ‖PhyslibQuantumOptics.CV.Parity.leg r a d‖ +
      ‖PhyslibQuantumOptics.CV.Parity.leg r c b‖
```

Hypotheses:

- `ha : a ≠ c`
- `hb : b ≠ d`

### `PhyslibQuantumOptics.CV.Parity.strict_bound`

Every finite squeezing and every choice of four real displacements
gives a strict bound, including repeated settings and reversed signs.

```lean
theorem PhyslibQuantumOptics.CV.Parity.strict_bound (r : ℝ) (u v : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) x y| <
    PhyslibQuantumOptics.CV.ceiling
```

### `PhyslibQuantumOptics.CV.Parity.scores`

Absolute scores allowed by arbitrary finite squeezing and real
displacements, taking any corner as the positive reference setting.

```lean
def PhyslibQuantumOptics.CV.Parity.scores : Set ℝ
```

Definition:

```lean
def scores : Set ℝ :=
  {s | ∃ (r : ℝ) (u v : Bool → ℝ) (x y : Bool), |Fine.score (table r u v) x y| = s}
```

### `PhyslibQuantumOptics.CV.Parity.supremum`

The sharp least upper bound is (8/3) · 3^(−1/8).

```lean
theorem PhyslibQuantumOptics.CV.Parity.supremum :
  IsLUB PhyslibQuantumOptics.CV.Parity.scores PhyslibQuantumOptics.CV.ceiling
```
