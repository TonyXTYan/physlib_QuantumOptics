# How little squeezing suffices for ideal displaced parity?

Module `PhyslibQuantumOptics.Sources.ParitySqueeze`, source [`PhyslibQuantumOptics/Sources/ParitySqueeze.lean`](../../../PhyslibQuantumOptics/Sources/ParitySqueeze.lean).

Keep one centre at zero on each arm. Separate the other centres from
zero by √t, with the relative sign chosen according to the pump.
The elementary exponential bounds give an explicit interval of squared
displacements witnessing a violation at every nonzero squeezing.
The interval is sufficient and makes no claim of optimality. The result
assumes perfect parity decisions on all preparations.

### `PhyslibQuantumOptics.CV.Parity.smallAlice`

Alice measures at zero and √t.

```lean
def PhyslibQuantumOptics.CV.Parity.smallAlice (t : ℝ) (x : Bool) : ℝ
```

Definition:

```lean
def smallAlice (t : ℝ) (x : Bool) : ℝ := if x then sqrt t else 0
```

### `PhyslibQuantumOptics.CV.Parity.smallBob`

Bob measures at zero and at distance √t, using opposite centres for
positive squeezing and equal centres for negative squeezing.

```lean
def PhyslibQuantumOptics.CV.Parity.smallBob (r t : ℝ) (y : Bool) : ℝ
```

Definition:

```lean
def smallBob (r t : ℝ) (y : Bool) : ℝ :=
  if y then (if 0 ≤ B r then -sqrt t else sqrt t) else 0
```

### `PhyslibQuantumOptics.CV.Parity.small_score`

Exact score of the four settings on the full record.

```lean
theorem PhyslibQuantumOptics.CV.Parity.small_score (r t : ℝ) (ht : 0 ≤ t) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.CV.Parity.table r (PhyslibQuantumOptics.CV.Parity.smallAlice t)
        (PhyslibQuantumOptics.CV.Parity.smallBob r t))
      false false =
    1 + 2 * Real.exp (-(PhyslibQuantumOptics.CV.A r * t)) -
      Real.exp (-(2 * (PhyslibQuantumOptics.CV.A r + |PhyslibQuantumOptics.CV.B r|) * t))
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.CV.Parity.window`

A sufficient upper limit on the squared displacement.

```lean
def PhyslibQuantumOptics.CV.Parity.window (r : ℝ) : ℝ
```

Definition:

```lean
def window (r : ℝ) := |B r| / (2 * A r * (A r + |B r|))
```

### `PhyslibQuantumOptics.CV.Parity.window_pos`

```lean
theorem PhyslibQuantumOptics.CV.Parity.window_pos {r : ℝ} (hr : r ≠ 0) :
  0 < PhyslibQuantumOptics.CV.Parity.window r
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibQuantumOptics.CV.Parity.small_violation`

Every squared displacement inside the window works. The bound uses
exp(−x) ≥ 1−x for each positive term and exp(−y) ≤ 1/(1+y) for the
subtracted term.

```lean
theorem PhyslibQuantumOptics.CV.Parity.small_violation (r t : ℝ) (ht : 0 < t)
  (hw : t < PhyslibQuantumOptics.CV.Parity.window r) :
  2 <
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.CV.Parity.table r (PhyslibQuantumOptics.CV.Parity.smallAlice t)
        (PhyslibQuantumOptics.CV.Parity.smallBob r t))
      false false
```

Hypotheses:

- `ht : 0 < t`
- `hw : t < PhyslibQuantumOptics.CV.Parity.window r`

### `PhyslibQuantumOptics.CV.Parity.violation_iff`

Nonzero squeezing is necessary and sufficient for a violation with
some pair of real centres per station.

```lean
theorem PhyslibQuantumOptics.CV.Parity.violation_iff (r : ℝ) :
  (∃ u v,
      2 <
        PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) false
          false) ↔
    r ≠ 0
```

### `PhyslibQuantumOptics.CV.Parity.nonlocal_iff`

The same criterion using locality of the whole probability table.

```lean
theorem PhyslibQuantumOptics.CV.Parity.nonlocal_iff (r : ℝ) :
  (∃ u v, PhyslibQuantumOptics.CV.Parity.table r u v ∉ PhyslibQuantumMechanics.Fine.localPolytope) ↔
    r ≠ 0
```
