# Displaced-parity tables at arbitrary phase-space centres

Module `PhyslibQuantumOptics.Sources.ParityPhase`, source [`PhyslibQuantumOptics/Sources/ParityPhase.lean`](../../../PhyslibQuantumOptics/Sources/ParityPhase.lean).

The two single-mode means depend only on the two radii. The joint
mean also depends on the real part of the product of the complex
centres, which ranges between the negative and positive product of
the radii. Each probability therefore lies between two real-displacement
probabilities obtained from the squared parity projectors.

This comparison is per setting pair. Different pairs may require
different interpolations, so it gives no shared hidden-variable model.

### `PhyslibQuantumOptics.CV.Phase.radial`

Opposite directions of the two phase rotations have no effect
on the joint mean. The phase dependence enters through Re(a b).

```lean
theorem PhyslibQuantumOptics.CV.Phase.radial (r : ℝ) (a b : ℂ) :
  PhyslibQuantumOptics.CV.Phase.joint r a b =
    Real.exp
      (-(PhyslibQuantumOptics.CV.A r * (‖a‖ ^ 2 + ‖b‖ ^ 2)) +
        2 * PhyslibQuantumOptics.CV.B r * (a * b).re)
```

### `PhyslibQuantumOptics.CV.Phase.joint_between`

At fixed radii both extreme correlations are realised on the position axis.

```lean
theorem PhyslibQuantumOptics.CV.Phase.joint_between (r : ℝ) (a b : ℂ) :
  PhyslibQuantumOptics.CV.Phase.joint r a b ∈
    Set.uIcc (PhyslibQuantumOptics.CV.joint r ‖a‖ ‖b‖) (PhyslibQuantumOptics.CV.joint r ‖a‖ (-‖b‖))
```

### `PhyslibQuantumOptics.CV.Phase.table`

Conditional parity probabilities including the two single-mode biases.

```lean
def PhyslibQuantumOptics.CV.Phase.table (r : ℝ) (u v : Bool → ℂ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table := fun x y a b =>
  (1 + sign a * marginal r (u x) + sign b * marginal r (v y) +
    sign a * sign b * joint r (u x) (v y)) / 4
```

### `PhyslibQuantumOptics.CV.Phase.cell`

```lean
theorem PhyslibQuantumOptics.CV.Phase.cell (r : ℝ) (u v : Bool → ℂ) (x y a b : Bool) :
  PhyslibQuantumOptics.CV.Phase.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.Phase.marginal r (u x) +
          PhyslibQuantumOptics.CV.Parity.sign b * PhyslibQuantumOptics.CV.Phase.marginal r (v y) +
        PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.Parity.sign b *
          PhyslibQuantumOptics.CV.Phase.joint r (u x) (v y)) /
      4
```

### `PhyslibQuantumOptics.CV.Phase.real_eq`

Real centres reproduce the integrated real parity projections exactly.

```lean
theorem PhyslibQuantumOptics.CV.Phase.real_eq (r : ℝ) (u v : Bool → ℝ) :
  (PhyslibQuantumOptics.CV.Phase.table r (fun x => ↑(u x)) fun y => ↑(v y)) =
    PhyslibQuantumOptics.CV.Parity.table r u v
```

### `PhyslibQuantumOptics.CV.Phase.cell_between`

Bracket each cell by two real-centre cells with identical marginals.

```lean
theorem PhyslibQuantumOptics.CV.Phase.cell_between (r : ℝ) (u v : Bool → ℂ) (x y a b : Bool) :
  PhyslibQuantumOptics.CV.Phase.table r u v x y a b ∈
    Set.uIcc (PhyslibQuantumOptics.CV.Parity.table r (fun i => ‖u i‖) (fun j => ‖v j‖) x y a b)
      (PhyslibQuantumOptics.CV.Parity.table r (fun i => ‖u i‖) (fun j => -‖v j‖) x y a b)
```

### `PhyslibQuantumOptics.CV.Phase.row`

```lean
theorem PhyslibQuantumOptics.CV.Phase.row (r : ℝ) (u v : Bool → ℂ) (x y a : Bool) :
  ∑ b, PhyslibQuantumOptics.CV.Phase.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.Phase.marginal r (u x)) / 2
```

### `PhyslibQuantumOptics.CV.Phase.column`

```lean
theorem PhyslibQuantumOptics.CV.Phase.column (r : ℝ) (u v : Bool → ℂ) (x y b : Bool) :
  ∑ a, PhyslibQuantumOptics.CV.Phase.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign b * PhyslibQuantumOptics.CV.Phase.marginal r (v y)) / 2
```

### `PhyslibQuantumOptics.CV.Phase.valid`

```lean
theorem PhyslibQuantumOptics.CV.Phase.valid (r : ℝ) (u v : Bool → ℂ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.CV.Phase.table r u v)
```

### `PhyslibQuantumOptics.CV.Phase.no_signal`

```lean
theorem PhyslibQuantumOptics.CV.Phase.no_signal (r : ℝ) (u v : Bool → ℂ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.CV.Phase.table r u v)
```

### `PhyslibQuantumOptics.CV.Phase.corr`

```lean
theorem PhyslibQuantumOptics.CV.Phase.corr (r : ℝ) (u v : Bool → ℂ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.CV.Phase.table r u v) x y =
    PhyslibQuantumOptics.CV.Phase.joint r (u x) (v y)
```

### `PhyslibQuantumOptics.CV.Phase.score`

```lean
theorem PhyslibQuantumOptics.CV.Phase.score (r : ℝ) (u v : Bool → ℂ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Phase.table r u v) x y =
    PhyslibQuantumOptics.CV.Phase.joint r (u x) (v y) +
          PhyslibQuantumOptics.CV.Phase.joint r (u x) (v !y) +
        PhyslibQuantumOptics.CV.Phase.joint r (u !x) (v y) -
      PhyslibQuantumOptics.CV.Phase.joint r (u !x) (v !y)
```

### `PhyslibQuantumOptics.CV.Phase.vacuum_local`

Without squeezing the phases are irrelevant and all four settings
can be modelled by the real vacuum at the same radii.

```lean
theorem PhyslibQuantumOptics.CV.Phase.vacuum_local (u v : Bool → ℂ) :
  PhyslibQuantumOptics.CV.Phase.table 0 u v ∈ PhyslibQuantumMechanics.Fine.localPolytope
```
