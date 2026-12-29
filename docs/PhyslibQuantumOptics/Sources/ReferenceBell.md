# Born probabilities with two finite phase references

Module `PhyslibQuantumOptics.Sources.ReferenceBell`, source [`PhyslibQuantumOptics/Sources/ReferenceBell.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceBell.lean).

Compress each number-preserving POVM between the corresponding reference
vectors. The diagonal terms see all N + 1 occupations, whereas exactly N
adjacent pairs can interfere. The visibility is therefore N/(N + 1)
per station. Both extremes of the number distribution are included.

### `PhyslibQuantumOptics.Reference.visibility`

A single reference's transverse visibility.

```lean
def PhyslibQuantumOptics.Reference.visibility (N : ℕ) : ℝ
```

Definition:

```lean
def visibility (N : ℕ) : ℝ := (N : ℝ) / (N + 1)
```

### `PhyslibQuantumOptics.Reference.contrast`

Signed transverse contrast in the two fixed real measurement planes.

```lean
def PhyslibQuantumOptics.Reference.contrast (N M : ℕ) (φ ψ : ℝ) : ℝ
```

Definition:

```lean
def contrast (N M : ℕ) (φ ψ : ℝ) : ℝ := visibility N * visibility M * cos (φ - ψ)
```

### `PhyslibQuantumOptics.Reference.overlap`

Reference overlap for a pair of signal labels at equal local total.

```lean
def PhyslibQuantumOptics.Reference.overlap (N : ℕ) (reverse : Bool) (φ : ℝ) (i j : Bool) : ℂ
```

Definition:

```lean
def overlap (N : ℕ) (reverse : Bool) (φ : ℝ) (i j : Bool) : ℂ :=
  ∑ n : Fin (N + 1), ∑ m : Fin (N + 1),
    if total N reverse (i,n) = total N reverse (j,m) then
      flat N φ n * conj (flat N φ m) else 0
```

### `PhyslibQuantumOptics.Reference.overlap_diag`

```lean
theorem PhyslibQuantumOptics.Reference.overlap_diag (N : ℕ) (r : Bool) (φ : ℝ) (i : Bool) :
  PhyslibQuantumOptics.Reference.overlap N r φ i i = 1
```

### `PhyslibQuantumOptics.Reference.overlap_conj`

```lean
theorem PhyslibQuantumOptics.Reference.overlap_conj (N : ℕ) (r : Bool) (φ : ℝ) (i j : Bool) :
  PhyslibQuantumOptics.Reference.overlap N r φ j i =
    (starRingEnd ℂ) (PhyslibQuantumOptics.Reference.overlap N r φ i j)
```

### `PhyslibQuantumOptics.Reference.overlap_step`

Only neighbours survive, and each contributes the same phase.

```lean
theorem PhyslibQuantumOptics.Reference.overlap_step (N : ℕ) (r : Bool) (φ : ℝ) :
  (PhyslibQuantumOptics.Reference.overlap N r φ r !r) =
    ↑(PhyslibQuantumOptics.Reference.visibility N) * PhyslibQuantumMechanics.Bragg.ph φ
```

### `PhyslibQuantumOptics.Reference.reduced`

Row i, column j in the density-matrix contraction order.

```lean
def PhyslibQuantumOptics.Reference.reduced (N : ℕ) (φ : ℝ)
  (X : Matrix (PhyslibQuantumOptics.Reference.Port N) (PhyslibQuantumOptics.Reference.Port N) ℂ)
  (i j : Bool) : ℂ
```

Definition:

```lean
def reduced (N : ℕ) (φ : ℝ) (X : Matrix (Port N) (Port N) ℂ) (i j : Bool) : ℂ :=
  ∑ n, ∑ m, flat N φ n * conj (flat N φ m) * X (j,m) (i,n)
```

### `PhyslibQuantumOptics.Reference.reduce_test`

```lean
theorem PhyslibQuantumOptics.Reference.reduce_test (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ)
  (x a i j : Bool) :
  PhyslibQuantumOptics.Reference.reduced N φ
      ((PhyslibQuantumOptics.Reference.test N r A).effect x a) i j =
    PhyslibQuantumOptics.Reference.overlap N r φ i j *
      (PhyslibQuantumMechanics.Circuit.analyser (A x) 0 (PhyslibQuantumMechanics.Circuit.index a)
          (PhyslibQuantumMechanics.Circuit.index i) *
        (starRingEnd ℂ)
          (PhyslibQuantumMechanics.Circuit.analyser (A x) 0
            (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index j)))
```

### `PhyslibQuantumOptics.Reference.reduced_diag`

Every occupation contributes to the diagonal, including the
singleton sectors at zero and N + 1.

```lean
theorem PhyslibQuantumOptics.Reference.reduced_diag (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ)
  (x a i : Bool) :
  PhyslibQuantumOptics.Reference.reduced N φ
      ((PhyslibQuantumOptics.Reference.test N r A).effect x a) i i =
    ↑((1 +
          PhyslibQuantumMechanics.Circuit.sign i * PhyslibQuantumMechanics.Circuit.sign a *
            Real.cos (A x)) /
        2)
```

### `PhyslibQuantumOptics.Reference.reduced_cross`

The transverse entry acquires one unit of the reference phase
and the overlap of neighbouring occupations.

```lean
theorem PhyslibQuantumOptics.Reference.reduced_cross (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ)
  (x a i : Bool) :
  (PhyslibQuantumOptics.Reference.reduced N φ
      ((PhyslibQuantumOptics.Reference.test N r A).effect x a) i !i) =
    ↑(PhyslibQuantumOptics.Reference.visibility N *
          (PhyslibQuantumMechanics.Circuit.sign a * Real.sin (A x) / 2)) *
      PhyslibQuantumMechanics.Bragg.ph (if i = r then φ else -φ)
```

### `PhyslibQuantumOptics.Reference.table`

Born table for a single particle and the two product references.

```lean
def PhyslibQuantumOptics.Reference.table (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (density N M φ ψ) (test N false A) (test M true B)
```

### `PhyslibQuantumOptics.Reference.probability`

The entire binary law, with fair marginals and no discarded sectors.

```lean
theorem PhyslibQuantumOptics.Reference.probability (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.Reference.table N M φ ψ A B x y a b =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (Real.cos (A x) * Real.cos (B y) +
            PhyslibQuantumOptics.Reference.contrast N M φ ψ * Real.sin (A x) * Real.sin (B y))) /
      4
```
