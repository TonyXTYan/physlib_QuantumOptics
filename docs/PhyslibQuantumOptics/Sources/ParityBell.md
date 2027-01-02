# CHSH for displaced parity on two squeezed modes

Module `PhyslibQuantumOptics.Sources.ParityBell`, source [`PhyslibQuantumOptics/Sources/ParityBell.lean`](../../../PhyslibQuantumOptics/Sources/ParityBell.lean).

Each station chooses one of two real displacement centres. A perfect
parity measurement gives an even or odd bit on every preparation. The
probability of each pair is the integrated square of the corresponding
joint projection. This includes the vacuum component of the source.
The closed form retains the single-mode biases, which are needed when
a later readout operation is asymmetric.

The vacuum control factorises at arbitrary centres. With zero
displacements, even highly squeezed pairs give a local table.

### `PhyslibQuantumOptics.CV.Parity.table`

Complete conditional law. The two integrations are over position,
while the observed results a and b are the parity bits.

```lean
def PhyslibQuantumOptics.CV.Parity.table (r : ℝ) (u v : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table := fun x y a b =>
  ∫ s : ℝ, ∫ t : ℝ, (project (psi r) (u x) (v y) a b s t)^2
```

### `PhyslibQuantumOptics.CV.Parity.cell`

All sixteen cells follow from the three Gaussian reflection integrals.

```lean
theorem PhyslibQuantumOptics.CV.Parity.cell (r : ℝ) (u v : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.CV.Parity.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.marginal r (u x) +
          PhyslibQuantumOptics.CV.Parity.sign b * PhyslibQuantumOptics.CV.marginal r (v y) +
        PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.Parity.sign b *
          PhyslibQuantumOptics.CV.joint r (u x) (v y)) /
      4
```

### `PhyslibQuantumOptics.CV.Parity.row`

```lean
theorem PhyslibQuantumOptics.CV.Parity.row (r : ℝ) (u v : Bool → ℝ) (x y a : Bool) :
  ∑ b, PhyslibQuantumOptics.CV.Parity.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign a * PhyslibQuantumOptics.CV.marginal r (u x)) / 2
```

### `PhyslibQuantumOptics.CV.Parity.column`

```lean
theorem PhyslibQuantumOptics.CV.Parity.column (r : ℝ) (u v : Bool → ℝ) (x y b : Bool) :
  ∑ a, PhyslibQuantumOptics.CV.Parity.table r u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign b * PhyslibQuantumOptics.CV.marginal r (v y)) / 2
```

### `PhyslibQuantumOptics.CV.Parity.valid`

Positivity follows from the squared projection, normalisation from
summing the two local parity sectors.

```lean
theorem PhyslibQuantumOptics.CV.Parity.valid (r : ℝ) (u v : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.CV.Parity.table r u v)
```

### `PhyslibQuantumOptics.CV.Parity.no_signal`

```lean
theorem PhyslibQuantumOptics.CV.Parity.no_signal (r : ℝ) (u v : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.CV.Parity.table r u v)
```

### `PhyslibQuantumOptics.CV.Parity.corr`

```lean
theorem PhyslibQuantumOptics.CV.Parity.corr (r : ℝ) (u v : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.CV.Parity.table r u v) x y =
    PhyslibQuantumOptics.CV.joint r (u x) (v y)
```

### `PhyslibQuantumOptics.CV.Parity.score`

```lean
theorem PhyslibQuantumOptics.CV.Parity.score (r : ℝ) (u v : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) x y =
    PhyslibQuantumOptics.CV.joint r (u x) (v y) + PhyslibQuantumOptics.CV.joint r (u x) (v !y) +
        PhyslibQuantumOptics.CV.joint r (u !x) (v y) -
      PhyslibQuantumOptics.CV.joint r (u !x) (v !y)
```

### `PhyslibQuantumOptics.CV.Parity.local_iff`

The four upper CHSH bounds suffice because the Gaussian correlation
is positive and the subtracted term is at most one.

```lean
theorem PhyslibQuantumOptics.CV.Parity.local_iff (r : ℝ) (u v : Bool → ℝ) :
  PhyslibQuantumOptics.CV.Parity.table r u v ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    ∀ (x y : Bool),
      PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) x y ≤ 2
```

### `PhyslibQuantumOptics.CV.Parity.vacuum_cell`

With the pump off, the two parity bits are independent.

```lean
theorem PhyslibQuantumOptics.CV.Parity.vacuum_cell (u v : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.CV.Parity.table 0 u v x y a b =
    (1 + PhyslibQuantumOptics.CV.Parity.sign a * Real.exp (-u x ^ 2)) / 2 *
      ((1 + PhyslibQuantumOptics.CV.Parity.sign b * Real.exp (-v y ^ 2)) / 2)
```

### `PhyslibQuantumOptics.CV.Parity.vacuum_local`

The product vacuum is local for every choice of displacement centres.

```lean
theorem PhyslibQuantumOptics.CV.Parity.vacuum_local (u v : Bool → ℝ) :
  PhyslibQuantumOptics.CV.Parity.table 0 u v ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.CV.Parity.centred`

With no displacement both modes always have the same parity.

```lean
theorem PhyslibQuantumOptics.CV.Parity.centred (r : ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.CV.Parity.table r 0 0) x y = 1
```

### `PhyslibQuantumOptics.CV.Parity.centred_local`

```lean
theorem PhyslibQuantumOptics.CV.Parity.centred_local (r : ℝ) :
  PhyslibQuantumOptics.CV.Parity.table r 0 0 ∈ PhyslibQuantumMechanics.Fine.localPolytope
```
