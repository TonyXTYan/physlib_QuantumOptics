# CHSH with a finite shared phase reference

Module `PhyslibQuantumOptics.Sources.ReferenceAxes`, source [`PhyslibQuantumOptics/Sources/ReferenceAxes.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceAxes.lean).

The optimum is over the polar angles of `Reference.test` at fixed
reference phases. It need not bound other number-conserving POVMs.
The longitudinal correlation stays perfect, so any nonzero transverse
contrast suffices for violation at ideal readout.

### `PhyslibQuantumOptics.Reference.visibility_range`

```lean
theorem PhyslibQuantumOptics.Reference.visibility_range (N : ℕ) :
  PhyslibQuantumOptics.Reference.visibility N ∈ Set.Ico 0 1
```

### `PhyslibQuantumOptics.Reference.contrast_bound`

```lean
theorem PhyslibQuantumOptics.Reference.contrast_bound (N M : ℕ) (φ ψ : ℝ) :
  |PhyslibQuantumOptics.Reference.contrast N M φ ψ| < 1
```

### `PhyslibQuantumOptics.Reference.table_eq`

Equivalent table with unit weight and signed transverse contrast.

```lean
theorem PhyslibQuantumOptics.Reference.table_eq (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Reference.table N M φ ψ A B =
    PhyslibQuantumMechanics.Activation.table 1 (PhyslibQuantumOptics.Reference.contrast N M φ ψ) A 0
      B 0
```

### `PhyslibQuantumOptics.Reference.valid`

```lean
theorem PhyslibQuantumOptics.Reference.valid (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.Reference.table N M φ ψ A B)
```

### `PhyslibQuantumOptics.Reference.marginals`

```lean
theorem PhyslibQuantumOptics.Reference.marginals (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y a : Bool) :
  ∑ b, PhyslibQuantumOptics.Reference.table N M φ ψ A B x y a b = 1 / 2 ∧
    ∑ b, PhyslibQuantumOptics.Reference.table N M φ ψ A B x y b a = 1 / 2
```

### `PhyslibQuantumOptics.Reference.no_signal`

```lean
theorem PhyslibQuantumOptics.Reference.no_signal (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.Reference.table N M φ ψ A B)
```

### `PhyslibQuantumOptics.Reference.corr`

```lean
theorem PhyslibQuantumOptics.Reference.corr (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.Reference.table N M φ ψ A B) x y =
    Real.cos (A x) * Real.cos (B y) +
      PhyslibQuantumOptics.Reference.contrast N M φ ψ * Real.sin (A x) * Real.sin (B y)
```

### `PhyslibQuantumOptics.Reference.tilted`

Alice measures Z and X. Bob tilts either way by arctan of the
signed contrast, with the signal labels reversed as in `test`.

```lean
def PhyslibQuantumOptics.Reference.tilted (N M : ℕ) (φ ψ : ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def tilted : Fine.Table :=
  table N M φ ψ Circuit.alice (Activation.tilt (contrast N M φ ψ))
```

### `PhyslibQuantumOptics.Reference.tilted_score`

```lean
theorem PhyslibQuantumOptics.Reference.tilted_score (N M : ℕ) (φ ψ : ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.tilted N M φ ψ) false false =
    2 * √(1 + PhyslibQuantumOptics.Reference.contrast N M φ ψ ^ 2)
```

### `PhyslibQuantumOptics.Reference.bound`

Every facet and all polar angles obey the same bound.

```lean
theorem PhyslibQuantumOptics.Reference.bound (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.table N M φ ψ A B) x y| ≤
    2 * √(1 + PhyslibQuantumOptics.Reference.contrast N M φ ψ ^ 2)
```

### `PhyslibQuantumOptics.Reference.maximum`

The exact maximum for this family of analysers at fixed phases.

```lean
theorem PhyslibQuantumOptics.Reference.maximum (N M : ℕ) (φ ψ : ℝ) :
  IsGreatest
    {s |
      ∃ A B,
        |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.table N M φ ψ A B) false
              false| =
          s}
    (2 * √(1 + PhyslibQuantumOptics.Reference.contrast N M φ ψ ^ 2))
```

### `PhyslibQuantumOptics.Reference.tilted_violation_iff`

```lean
theorem PhyslibQuantumOptics.Reference.tilted_violation_iff (N M : ℕ) (φ ψ : ℝ) :
  2 <
      PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.tilted N M φ ψ) false
        false ↔
    N ≠ 0 ∧ M ≠ 0 ∧ Real.cos (φ - ψ) ≠ 0
```

### `PhyslibQuantumOptics.Reference.all_local_iff`

A missing reference or a phase difference in quadrature removes
all interference accessible to the fixed real measurement planes.

```lean
theorem PhyslibQuantumOptics.Reference.all_local_iff (N M : ℕ) (φ ψ : ℝ) :
  (∀ (A B : Bool → ℝ),
      PhyslibQuantumOptics.Reference.table N M φ ψ A B ∈
        PhyslibQuantumMechanics.Fine.localPolytope) ↔
    N = 0 ∨ M = 0 ∨ Real.cos (φ - ψ) = 0
```

### `PhyslibQuantumOptics.Reference.nine`

Each reference occupies just ten levels, zero through nine.
The common absolute phase is arbitrary.

```lean
theorem PhyslibQuantumOptics.Reference.nine (φ : ℝ) :
  257 / 100 <
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.tilted 9 9 φ φ) false false
```

### `PhyslibQuantumOptics.Reference.strict`

At finite cut-offs even the best real-plane score is strictly
below the Tsirelson bound.

```lean
theorem PhyslibQuantumOptics.Reference.strict (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.table N M φ ψ A B) x y| <
    2 * √2
```

### `PhyslibQuantumOptics.Reference.aligned_limit`

Equal, aligned references recover the Tsirelson score in the limit.

```lean
theorem PhyslibQuantumOptics.Reference.aligned_limit (φ : ℝ) :
  Filter.Tendsto
    (fun n =>
      PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.tilted n n φ φ) false
        false)
    Filter.atTop (nhds (2 * √2))
```
