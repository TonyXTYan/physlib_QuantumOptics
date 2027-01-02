# Locality of all binary homodyne binnings on a squeezed pair

Module `PhyslibQuantumOptics.Sources.HomodyneBell`, source [`PhyslibQuantumOptics/Sources/HomodyneBell.lean`](../../../PhyslibQuantumOptics/Sources/HomodyneBell.lean).

Each station uses its own setting and quadrature value to stochastically
assign one of two bits. The same four vacuum coordinates realise all
the incompatible pairs of analogue distributions. Applying local readout
to those coordinates gives a joint extension to four answers.

This includes arbitrary measurable bin boundaries and assigning a fixed
bit on failure. There must be an answer on every trial. Selecting only
pairs with two successful readings is outside the measurement class.

### `PhyslibQuantumOptics.Homodyne.binned`

Probability of a reported pair from any family of analogue readings.
Here false is +1, true is −1. Conditional on the two readings, the
readout noises are independent.

```lean
def PhyslibQuantumOptics.Homodyne.binned (ν : Bool → Bool → MeasureTheory.Measure (ℝ × ℝ))
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def binned (ν : Bool → Bool → Measure (ℝ × ℝ)) (L R : Fine.Response ℝ) :
    Fine.Table := fun x y a b => ∫ z, L.mass x a z.1 * R.mass y b z.2 ∂ν x y
```

### `PhyslibQuantumOptics.Homodyne.table`

The phase in either arm can be chosen freely for each of its settings.

```lean
def PhyslibQuantumOptics.Homodyne.table (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (r : ℝ) (θ φ : Bool → ℝ) (L R : Fine.Response ℝ) : Fine.Table :=
  binned (fun x y => law r (θ x) (φ y)) L R
```

### `PhyslibQuantumOptics.Homodyne.cell`

Every cell follows from a single common sample law independent of
the chosen settings.

```lean
theorem PhyslibQuantumOptics.Homodyne.cell (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.Homodyne.table r θ φ L R x y a b =
    ∫ (z : PhyslibQuantumOptics.Homodyne.Sample),
      L.mass x a (PhyslibQuantumOptics.Homodyne.left r (θ x) z) *
        R.mass y b
          (PhyslibQuantumOptics.Homodyne.right r (φ y) z) ∂PhyslibQuantumOptics.Homodyne.source
```

### `PhyslibQuantumOptics.Homodyne.joint_answers`

A single probability distribution over the four local answers exists.

```lean
theorem PhyslibQuantumOptics.Homodyne.joint_answers (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) :
  PhyslibQuantumMechanics.Fine.HasJoint (PhyslibQuantumOptics.Homodyne.table r θ φ L R)
```

### `PhyslibQuantumOptics.Homodyne.local_table`

The entire table is in the local polytope for every choice of
squeezing, phases and local probability kernels.

```lean
theorem PhyslibQuantumOptics.Homodyne.local_table (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) :
  PhyslibQuantumOptics.Homodyne.table r θ φ L R ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.Homodyne.valid`

```lean
theorem PhyslibQuantumOptics.Homodyne.valid (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.Homodyne.table r θ φ L R)
```

### `PhyslibQuantumOptics.Homodyne.no_signal`

```lean
theorem PhyslibQuantumOptics.Homodyne.no_signal (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.Homodyne.table r θ φ L R)
```

### `PhyslibQuantumOptics.Homodyne.facets`

```lean
theorem PhyslibQuantumOptics.Homodyne.facets (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) :
  PhyslibQuantumMechanics.Fine.Facets (PhyslibQuantumOptics.Homodyne.table r θ φ L R)
```

### `PhyslibQuantumOptics.Homodyne.local_of_spectrum`

For measured distributions only the four pairwise Weyl calibrations
are needed. No joint law of incompatible quadratures is assumed.

```lean
theorem PhyslibQuantumOptics.Homodyne.local_of_spectrum (r : ℝ) (θ φ : Bool → ℝ)
  (L R : PhyslibQuantumMechanics.Fine.Response ℝ) (ν : Bool → Bool → MeasureTheory.Measure (ℝ × ℝ))
  [∀ (x y : Bool), MeasureTheory.IsFiniteMeasure (ν x y)]
  (h : ∀ (x y : Bool), PhyslibQuantumOptics.Homodyne.Reads r (θ x) (φ y) (ν x y)) :
  PhyslibQuantumOptics.Homodyne.binned ν L R ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `[∀ (x y : Bool), MeasureTheory.IsFiniteMeasure (ν x y)]`
- `h : ∀ (x y : Bool), PhyslibQuantumOptics.Homodyne.Reads r (θ x) (φ y) (ν x y)`

### `PhyslibQuantumOptics.Homodyne.threshold`

Return +1 for a reading at or above the setting's threshold.

```lean
def PhyslibQuantumOptics.Homodyne.threshold (c : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Response ℝ
```

Definition:

```lean
def threshold (c : Bool → ℝ) : Fine.Response ℝ where
  mass x a z := if c x ≤ z then (if a then 0 else 1) else (if a then 1 else 0)
  measurable x a :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  nonneg x a z := by cases a <;> split <;> simp
  total x z := by by_cases h : c x ≤ z <;> simp [h]
```

### `PhyslibQuantumOptics.Homodyne.signBin`

Sign binning with a tie assigned to +1.

```lean
def PhyslibQuantumOptics.Homodyne.signBin : PhyslibQuantumMechanics.Fine.Response ℝ
```

Definition:

```lean
def signBin := threshold 0
```

### `PhyslibQuantumOptics.Homodyne.inefficient`

Keep a local bit with probability η, otherwise register −1.
On a double miss the output pair is therefore (−1,−1).

```lean
def PhyslibQuantumOptics.Homodyne.inefficient (η : Bool → ↑(Set.Icc 0 1))
  (D : PhyslibQuantumMechanics.Fine.Response ℝ) : PhyslibQuantumMechanics.Fine.Response ℝ
```

Definition:

```lean
def inefficient (η : Bool → Set.Icc (0:ℝ) 1) (D : Fine.Response ℝ) :
    Fine.Response ℝ where
  mass x a z := (η x).val * D.mass x a z + if a then 1 - (η x).val else 0
  measurable x a := (measurable_const.mul (D.measurable x a)).add measurable_const
  nonneg x a z := add_nonneg (mul_nonneg (η x).property.1 (D.nonneg x a z))
    (by split; exact sub_nonneg.mpr (η x).property.2; exact le_rfl)
  total x z := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, D.total]
    simp
```

### `PhyslibQuantumOptics.Homodyne.constant`

A permissible coarse graining assigning +1 to the whole real line.

```lean
def PhyslibQuantumOptics.Homodyne.constant : PhyslibQuantumMechanics.Fine.Response ℝ
```

Definition:

```lean
def constant : Fine.Response ℝ where
  mass _ a _ := if a then 0 else 1
  measurable _ _ := measurable_const
  nonneg _ a _ := by cases a <;> simp
  total _ _ := by simp
```

### `PhyslibQuantumOptics.Homodyne.saturated`

The class includes the local extremal score even for entangled states.

```lean
theorem PhyslibQuantumOptics.Homodyne.saturated (r : ℝ) (θ φ : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.Homodyne.table r θ φ PhyslibQuantumOptics.Homodyne.constant
        PhyslibQuantumOptics.Homodyne.constant)
      x y =
    2
```

### `PhyslibQuantumOptics.Homodyne.maximum`

Exact maximum for each fixed squeezing and each fixed choice of phases
when arbitrary local binnings are allowed.

```lean
theorem PhyslibQuantumOptics.Homodyne.maximum (r : ℝ) (θ φ : Bool → ℝ) :
  IsGreatest
    {s |
      ∃ D E,
        s =
          |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Homodyne.table r θ φ D E) false
              false|}
    2
```
