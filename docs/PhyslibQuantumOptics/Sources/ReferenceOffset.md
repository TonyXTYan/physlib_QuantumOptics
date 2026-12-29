# Local compensation of a relative reference phase

Module `PhyslibQuantumOptics.Sources.ReferenceOffset`, source [`PhyslibQuantumOptics/Sources/ReferenceOffset.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceOffset.lean).

Alice may rotate her reference mode by a fixed angle before either
measurement. This control commutes with her total number, including
at the occupation cut-off. The resulting probabilities agree with
a shift of Alice's source phase for every admissible pair of tests.
The angle need not depend on the trial or the shared random phase.

### `PhyslibQuantumOptics.Reference.offset`

Alice rotates only the reference mode and then applies her original
binary measurement. Both settings receive the same phase offset.

```lean
def PhyslibQuantumOptics.Reference.offset (N : ℕ) (δ : ℝ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false)) :
  PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false)
```

Definition:

```lean
def offset (N : ℕ) (δ : ℝ) (A : NumberSSR.Test (total N false)) : NumberSSR.Test (total N false) where
  effect x a := (turn N δ)ᴴ * A.effect x a * turn N δ
  positive x a := (A.positive x a).conjTranspose_mul_mul_same _
  complete x := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, A.complete, Matrix.mul_one]
    exact rotation_unitary _ _
  conserves x a := by
    apply commute_iff.mpr
    intro i j h
    rw [turn, numberRotation, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      A.off_block x a h, mul_zero, zero_mul]
```

### `PhyslibQuantumOptics.Reference.offset_law`

Moving the rotation from Alice's effects to the state changes only
her reference phase. This remains true after averaging the common phase.

```lean
theorem PhyslibQuantumOptics.Reference.offset_law (N M : ℕ) (φ ψ δ : ℝ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true)) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.shared N M φ ψ)
      (PhyslibQuantumOptics.Reference.offset N δ A) B =
    PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.density N M (φ + δ) ψ) A
      B
```

### `PhyslibQuantumOptics.Reference.offset_table`

The full table for the rotated finite-reference analysers.

```lean
theorem PhyslibQuantumOptics.Reference.offset_table (N M : ℕ) (φ ψ δ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.shared N M φ ψ)
      (PhyslibQuantumOptics.Reference.offset N δ (PhyslibQuantumOptics.Reference.test N false A))
      (PhyslibQuantumOptics.Reference.test M true B) =
    PhyslibQuantumOptics.Reference.table N M (φ + δ) ψ A B
```
