# Effective Schmidt number of a pure bipartite state

Module `PhyslibQuantumOptics.QuantumInfo.SchmidtNumber`, source [`PhyslibQuantumOptics/QuantumInfo/SchmidtNumber.lean`](../../../PhyslibQuantumOptics/QuantumInfo/SchmidtNumber.lean).

Bridge from the matrix-level Schmidt decomposition (`Schmidt.lean`) to Physlib's
`QuantumInfo` states: a ket `ψ : Ket (d₁ × d₂)` has coefficient matrix `M i j = ψ (i, j)`, and
`(pure ψ).traceRight` (the reduced state of the first factor) has matrix `M Mᴴ`.

* `effectiveSchmidtNumber ψ := 1 / purity ((pure ψ).traceRight)`, the participation ratio
  `K = 1 / ∑ₖ sₖ⁴` used in quantum optics (Law–Walmsley–Eberly; "Schmidt number" in much of the
  SPDC literature). It is real-valued and is **not** the Terhal–Horodecki Schmidt number, the
  integer that generalises the Schmidt rank to mixed states. For a pure state the Schmidt rank is
  `rank (coeffMatrix ψ)` (`SchmidtDecomposition.card_s_ne_zero`), and `K ≤ rank`.
* `effectiveSchmidtNumber_eq` : `K = 1 / ∑ₖ sₖ⁴` for *any* Schmidt decomposition, with `∑ₖ sₖ² = 1`.
* `purity_traceLeft_pure` : both reduced states have the same purity, so `K` is symmetric.
* `one_le_effectiveSchmidtNumber`, `effectiveSchmidtNumber_le_card_left`, `effectiveSchmidtNumber_le_card_right` :
  `1 ≤ K ≤ min (card d₁) (card d₂)`.
* `effectiveSchmidtNumber_le_rank` : `K ≤ rank (coeffMatrix ψ)`, the Schmidt rank.
* `effectiveSchmidtNumber_eq_one_iff` : `K = 1` iff `pure ψ` is separable (a product state).

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.coeffMatrix`

Coefficient matrix `M i j = ψ (i, j)` of a bipartite ket.

```lean
def PhyslibQuantumOptics.coeffMatrix.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] (ψ : Ket (d₁ × d₂)) : Matrix d₁ d₂ ℂ
```

Definition:

```lean
def coeffMatrix (ψ : Ket (d₁ × d₂)) : Matrix d₁ d₂ ℂ := Matrix.of fun i j => ψ (i, j)
```

### `PhyslibQuantumOptics.traceRight_pure_m`

The reduced state of the first factor is `M Mᴴ`.

```lean
theorem PhyslibQuantumOptics.traceRight_pure_m.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  (MState.pure ψ).traceRight.m =
    PhyslibQuantumOptics.coeffMatrix ψ * (PhyslibQuantumOptics.coeffMatrix ψ).conjTranspose
```

### `PhyslibQuantumOptics.traceLeft_pure_m`

The reduced state of the second factor is `(Mᴴ M)ᵀ`.

```lean
theorem PhyslibQuantumOptics.traceLeft_pure_m.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  (MState.pure ψ).traceLeft.m =
    ((PhyslibQuantumOptics.coeffMatrix ψ).conjTranspose *
        PhyslibQuantumOptics.coeffMatrix ψ).transpose
```

### `PhyslibQuantumOptics.purity_eq_re_trace`

```lean
theorem PhyslibQuantumOptics.purity_eq_re_trace.{u_3} {d : Type u_3} [Fintype d] [DecidableEq d]
  (ρ : MState d) : ↑ρ.purity = (ρ.m * ρ.m).trace.re
```

### `PhyslibQuantumOptics.trace_coeffMatrix_mul_conjTranspose`

```lean
theorem PhyslibQuantumOptics.trace_coeffMatrix_mul_conjTranspose.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  (PhyslibQuantumOptics.coeffMatrix ψ * (PhyslibQuantumOptics.coeffMatrix ψ).conjTranspose).trace =
    1
```

### `PhyslibQuantumOptics.purity_traceRight_pure`

```lean
theorem PhyslibQuantumOptics.purity_traceRight_pure.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  ↑(MState.pure ψ).traceRight.purity =
    (PhyslibQuantumOptics.coeffMatrix ψ * (PhyslibQuantumOptics.coeffMatrix ψ).conjTranspose *
          (PhyslibQuantumOptics.coeffMatrix ψ *
            (PhyslibQuantumOptics.coeffMatrix ψ).conjTranspose)).trace.re
```

### `PhyslibQuantumOptics.purity_traceLeft_pure`

Both reduced states of a pure state have the same purity.

```lean
theorem PhyslibQuantumOptics.purity_traceLeft_pure.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  ↑(MState.pure ψ).traceLeft.purity = ↑(MState.pure ψ).traceRight.purity
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber`

**Effective Schmidt number** `K = 1 / Tr(ρ_A²)` of a pure bipartite state (the participation
ratio of the Schmidt weights). Not the integer Terhal–Horodecki Schmidt number; see the module
docstring.

```lean
def PhyslibQuantumOptics.effectiveSchmidtNumber.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) : ℝ
```

Definition:

```lean
noncomputable def effectiveSchmidtNumber : ℝ := 1 / ((MState.pure ψ).traceRight.purity : ℝ)
```

### `PhyslibQuantumOptics.SchmidtDecomposition.sum_sq`

Schmidt coefficients of a normalised state satisfy `∑ₖ sₖ² = 1`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.sum_sq.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂))
  (D : PhyslibQuantumOptics.SchmidtDecomposition (PhyslibQuantumOptics.coeffMatrix ψ)) :
  ∑ k, D.s k ^ 2 = 1
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_eq`

**`K = 1 / ∑ₖ sₖ⁴`** for every Schmidt decomposition of `ψ`.

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_eq.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂))
  (D : PhyslibQuantumOptics.SchmidtDecomposition (PhyslibQuantumOptics.coeffMatrix ψ)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ = 1 / ∑ k, D.s k ^ 4
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_eq_traceLeft`

`K` computed from either reduced state.

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_eq_traceLeft.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ = 1 / ↑(MState.pure ψ).traceLeft.purity
```

### `PhyslibQuantumOptics.one_le_card_mul_purity`

```lean
theorem PhyslibQuantumOptics.one_le_card_mul_purity.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  1 ≤ ↑(Fintype.card d₁) * ↑(MState.pure ψ).traceRight.purity
```

### `PhyslibQuantumOptics.one_le_card_right_mul_purity`

```lean
theorem PhyslibQuantumOptics.one_le_card_right_mul_purity.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  1 ≤ ↑(Fintype.card d₂) * ↑(MState.pure ψ).traceRight.purity
```

### `PhyslibQuantumOptics.purity_traceRight_pos`

```lean
theorem PhyslibQuantumOptics.purity_traceRight_pos.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  0 < ↑(MState.pure ψ).traceRight.purity
```

### `PhyslibQuantumOptics.one_le_effectiveSchmidtNumber`

`K ≥ 1`.

```lean
theorem PhyslibQuantumOptics.one_le_effectiveSchmidtNumber.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  1 ≤ PhyslibQuantumOptics.effectiveSchmidtNumber ψ
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_le_card_left`

`K ≤ card d₁`.

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_le_card_left.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ ≤ ↑(Fintype.card d₁)
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_le_card_right`

`K ≤ card d₂`.

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_le_card_right.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ ≤ ↑(Fintype.card d₂)
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_le_rank`

**`K ≤` Schmidt rank.** At most `rank M` Schmidt weights are nonzero, so by Cauchy–Schwarz
over them `1 = (∑ sₖ²)² ≤ rank M · ∑ sₖ⁴`.

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_le_rank.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ ≤ ↑(PhyslibQuantumOptics.coeffMatrix ψ).rank
```

### `PhyslibQuantumOptics.effectiveSchmidtNumber_eq_one_iff`

**`K = 1` iff the pure state is separable** (a product state).

```lean
theorem PhyslibQuantumOptics.effectiveSchmidtNumber_eq_one_iff.{u_1, u_2} {d₁ : Type u_1} {d₂ : Type u_2}
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  PhyslibQuantumOptics.effectiveSchmidtNumber ψ = 1 ↔ (MState.pure ψ).IsSeparable
```
