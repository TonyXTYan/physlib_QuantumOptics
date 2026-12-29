# Reflections about arbitrary phase-space centres

Module `PhyslibQuantumOptics.Sources.PhaseOverlap`, source [`PhyslibQuantumOptics/Sources/PhaseOverlap.lean`](../../../PhyslibQuantumOptics/Sources/PhaseOverlap.lean).

In the position representation a displaced parity performs a reflection
about the position centre and supplies a phase from the momentum centre.
The squared operation is the identity. The Gaussian overlaps below
derive both one-arm means and the joint expectation for complex settings.
The conjugation on the bra is redundant because the source is real.

### `PhyslibQuantumOptics.CV.Phase.kick`

Phase multiplying a reflection of x about the position centre a.re.
The imaginary part is the momentum displacement in oscillator units.

```lean
def PhyslibQuantumOptics.CV.Phase.kick (a : ℂ) (x : ℝ) : ℂ
```

Definition:

```lean
def kick (a : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((↑(2*a.im*(x-a.re)) : ℂ) * I)
```

### `PhyslibQuantumOptics.CV.Phase.kick_norm`

```lean
theorem PhyslibQuantumOptics.CV.Phase.kick_norm (a : ℂ) (x : ℝ) :
  ‖PhyslibQuantumOptics.CV.Phase.kick a x‖ = 1
```

### `PhyslibQuantumOptics.CV.Phase.kick_twice`

A second reflection cancels the phase of the first.

```lean
theorem PhyslibQuantumOptics.CV.Phase.kick_twice (a : ℂ) (x : ℝ) :
  PhyslibQuantumOptics.CV.Phase.kick a x * PhyslibQuantumOptics.CV.Phase.kick a (2 * a.re - x) = 1
```

### `PhyslibQuantumOptics.CV.Phase.level`

Displace a number level in both position and momentum. The
choice of overall phase is immaterial.

```lean
def PhyslibQuantumOptics.CV.Phase.level (a : ℂ) (n : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
def level (a : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((↑(a.im*x) : ℂ) * I) * Parity.level a.re n x
```

### `PhyslibQuantumOptics.CV.Phase.level_reflect`

On each displaced number state the modulated reflection reads the
same parity as a number measurement after undoing the displacement.

```lean
theorem PhyslibQuantumOptics.CV.Phase.level_reflect (a : ℂ) (n : ℕ) (x : ℝ) :
  PhyslibQuantumOptics.CV.Phase.kick a x * PhyslibQuantumOptics.CV.Phase.level a n (2 * a.re - x) =
    (-1) ^ n * PhyslibQuantumOptics.CV.Phase.level a n x
```

### `PhyslibQuantumOptics.CV.Phase.left_overlap`

First displaced parity, with no operation on the second mode.

```lean
theorem PhyslibQuantumOptics.CV.Phase.left_overlap (r : ℝ) (a : ℂ) :
  ∫ (x : ℝ) (y : ℝ),
      ↑(PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a.re - x) y) *
        PhyslibQuantumOptics.CV.Phase.kick a x =
    ↑(PhyslibQuantumOptics.CV.Phase.marginal r a)
```

### `PhyslibQuantumOptics.CV.Phase.right_overlap`

Second displaced parity, with no operation on the first mode.

```lean
theorem PhyslibQuantumOptics.CV.Phase.right_overlap (r : ℝ) (b : ℂ) :
  ∫ (x : ℝ) (y : ℝ),
      ↑(PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x (2 * b.re - y)) *
        PhyslibQuantumOptics.CV.Phase.kick b y =
    ↑(PhyslibQuantumOptics.CV.Phase.marginal r b)
```

### `PhyslibQuantumOptics.CV.Phase.joint_overlap`

The joint overlap factors into position and momentum kernels. The
second momentum appears with opposite sign to the second position.

```lean
theorem PhyslibQuantumOptics.CV.Phase.joint_overlap (r : ℝ) (a b : ℂ) :
  ∫ (x : ℝ) (y : ℝ),
      ↑(PhyslibQuantumOptics.CV.psi r x y *
              PhyslibQuantumOptics.CV.psi r (2 * a.re - x) (2 * b.re - y)) *
          PhyslibQuantumOptics.CV.Phase.kick a x *
        PhyslibQuantumOptics.CV.Phase.kick b y =
    ↑(PhyslibQuantumOptics.CV.Phase.joint r a b)
```
