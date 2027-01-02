# Optimal CHSH score for displaced parity

Module `PhyslibQuantumOptics.Sources.PhaseOptimum`, source [`PhyslibQuantumOptics/Sources/PhaseOptimum.lean`](../../../PhyslibQuantumOptics/Sources/PhaseOptimum.lean).

Allow both position and momentum displacements on each arm. Every
finite squeeze gives a strict upper bound. Real displacements alone
approach it, so adding the other quadrature leaves the supremum
unchanged. The result ranges over all squeezes, with the same state
and an ideal parity measurement in each of the four cells.

### `PhyslibQuantumOptics.CV.Phase.rotate`

Rotating one set of centres and counter-rotating the other
preserves every cell, including both marginal biases.

```lean
theorem PhyslibQuantumOptics.CV.Phase.rotate (r : ℝ) (u v : Bool → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
  (PhyslibQuantumOptics.CV.Phase.table r (fun x => z * u x) fun y => (starRingEnd ℂ) z * v y) =
    PhyslibQuantumOptics.CV.Phase.table r u v
```

Hypotheses:

- `hz : ‖z‖ = 1`

### `PhyslibQuantumOptics.CV.Phase.strict_bound`

A strict inequality for all choices of finite parameters, including
reversed signs and every CHSH facet.

```lean
theorem PhyslibQuantumOptics.CV.Phase.strict_bound (r : ℝ) (u v : Bool → ℂ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Phase.table r u v) x y| <
    PhyslibQuantumOptics.CV.ceiling
```

### `PhyslibQuantumOptics.CV.Phase.scores`

Absolute scores for the full family of phase-space settings.

```lean
def PhyslibQuantumOptics.CV.Phase.scores : Set ℝ
```

Definition:

```lean
def scores : Set ℝ :=
  {s | ∃ (r : ℝ) (u v : Bool → ℂ) (x y : Bool), |Fine.score (table r u v) x y| = s}
```

### `PhyslibQuantumOptics.CV.Phase.supremum`

Allowing both quadratures leaves the sharp supremum unchanged.

```lean
theorem PhyslibQuantumOptics.CV.Phase.supremum :
  IsLUB PhyslibQuantumOptics.CV.Phase.scores PhyslibQuantumOptics.CV.ceiling
```

### `PhyslibQuantumOptics.CV.Phase.unattained`

The upper endpoint cannot itself be reached by any finite squeeze.

```lean
theorem PhyslibQuantumOptics.CV.Phase.unattained :
  PhyslibQuantumOptics.CV.ceiling ∉ PhyslibQuantumOptics.CV.Phase.scores
```

### `PhyslibQuantumOptics.CV.Phase.enclosure`

An enclosure certified by eighth powers.

```lean
theorem PhyslibQuantumOptics.CV.Phase.enclosure :
  2.32449 < PhyslibQuantumOptics.CV.ceiling ∧ PhyslibQuantumOptics.CV.ceiling < 2.32450
```
