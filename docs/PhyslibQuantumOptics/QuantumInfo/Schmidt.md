# Schmidt decomposition (matrix form)

Module `PhyslibQuantumOptics.QuantumInfo.Schmidt`, source [`PhyslibQuantumOptics/QuantumInfo/Schmidt.lean`](../../../PhyslibQuantumOptics/QuantumInfo/Schmidt.lean).

A pure bipartite state on `ℂ^m ⊗ ℂ^n` is a coefficient matrix `M : Matrix m n ℂ`,
`ψ = ∑ᵢⱼ M i j |i⟩|j⟩`. Its Schmidt decomposition is

  `M = U * diagonal s * W`,

with `U` unitary (Schmidt vectors of `A`, its columns), `s ≥ 0` (Schmidt coefficients) and the rows
of `W` orthonormal where `s ≠ 0` and zero where `s = 0` (Schmidt vectors of `B`). Equivalently
`ψ = ∑ₖ sₖ |uₖ⟩|wₖ⟩`.

Construction (`schmidt`): diagonalise the reduced state `ρ_A = M Mᴴ = U diag(λ) Uᴴ`; put
`N = Uᴴ M`, so `N Nᴴ = diag(λ)`, i.e. the rows of `N` are orthogonal with squared norms `λₖ`;
then `sₖ = √λₖ` and `W = diag(sₖ⁻¹) N`.

Invariance (`SchmidtDecomposition.mul_conjTranspose`): for *any* Schmidt decomposition,
`M Mᴴ = U diag(s²) Uᴴ`. Hence `Tr(M Mᴴ) = ∑ sₖ²` and `Tr((M Mᴴ)²) = ∑ sₖ⁴` are fixed by `M`, which
makes the effective Schmidt number `K = (∑ sₖ²)² / ∑ sₖ⁴` well defined.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.SchmidtDecomposition`

A Schmidt decomposition `M = U * diagonal s * W` of a coefficient matrix `M`.

```lean
structure PhyslibQuantumOptics.SchmidtDecomposition.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) : Type (max u_1 u_2)
```

Definition:

```lean
structure SchmidtDecomposition (M : Matrix m n ℂ) where
  /-- Unitary whose columns are the Schmidt vectors of the first factor. -/
  U : Matrix.unitaryGroup m ℂ
  /-- Schmidt coefficients. -/
  s : m → ℝ
  /-- Rows: Schmidt vectors of the second factor (zero where `s = 0`). -/
  W : Matrix m n ℂ
  s_nonneg : ∀ k, 0 ≤ s k
  W_mul_conjTranspose : W * Wᴴ = diagonal fun k => if s k = 0 then 0 else 1
  eq : M = (U : Matrix m m ℂ) * diagonal (fun k => (s k : ℂ)) * W
```

### `PhyslibQuantumOptics.SchmidtDecomposition.apply`

Entrywise form: `M i j = ∑ₖ sₖ U i k W k j`, i.e. `ψ = ∑ₖ sₖ |uₖ⟩|wₖ⟩`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.apply.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] {M : Matrix m n ℂ} (D : PhyslibQuantumOptics.SchmidtDecomposition M)
  (i : m) (j : n) : M i j = ∑ k, ↑(D.s k) * ↑D.U i k * D.W k j
```

### `PhyslibQuantumOptics.SchmidtDecomposition.W_orthonormal`

Orthonormality of the second-factor Schmidt vectors on the support of `s`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.W_orthonormal.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) (k l : m) (hk : D.s k ≠ 0) :
  ∑ j, D.W k j * star (D.W l j) = if k = l then 1 else 0
```

Hypotheses:

- `hk : D.s k ≠ 0`

### `PhyslibQuantumOptics.SchmidtDecomposition.W_eq_zero`

Rows of `W` vanish off the support of `s`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.W_eq_zero.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) (k : m) (hk : D.s k = 0) (j : n) : D.W k j = 0
```

Hypotheses:

- `hk : D.s k = 0`

### `PhyslibQuantumOptics.SchmidtDecomposition.mul_conjTranspose`

**Invariance.** For every Schmidt decomposition, `M Mᴴ = U diag(s²) Uᴴ`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.mul_conjTranspose.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) :
  M * M.conjTranspose = (↑D.U * Matrix.diagonal fun k => ↑(D.s k ^ 2)) * star ↑D.U
```

### `PhyslibQuantumOptics.SchmidtDecomposition.trace_mul_conjTranspose`

`Tr(M Mᴴ) = ∑ sₖ²` (the squared norm of the state).

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.trace_mul_conjTranspose.{u_1, u_2} {m : Type u_1}
  {n : Type u_2} [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) :
  (M * M.conjTranspose).trace = ∑ k, ↑(D.s k ^ 2)
```

### `PhyslibQuantumOptics.SchmidtDecomposition.trace_sq_mul_conjTranspose`

`Tr((M Mᴴ)²) = ∑ sₖ⁴`: the purity of the reduced state, in terms of Schmidt coefficients.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.trace_sq_mul_conjTranspose.{u_1, u_2} {m : Type u_1}
  {n : Type u_2} [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) :
  (M * M.conjTranspose * (M * M.conjTranspose)).trace = ∑ k, ↑(D.s k ^ 4)
```

### `PhyslibQuantumOptics.SchmidtDecomposition.card_s_ne_zero`

**Schmidt rank.** In *any* Schmidt decomposition, the number of nonzero coefficients is
`rank M`: `M Mᴴ = U diag(s²) Uᴴ` with `U` unitary, so `rank M = rank (M Mᴴ) = #{k | s k ≠ 0}`.

```lean
theorem PhyslibQuantumOptics.SchmidtDecomposition.card_s_ne_zero.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] {M : Matrix m n ℂ}
  (D : PhyslibQuantumOptics.SchmidtDecomposition M) : Fintype.card { k // D.s k ≠ 0 } = M.rank
```

### `PhyslibQuantumOptics.isHermitian_rhoA`

The reduced state `ρ_A = M Mᴴ` is Hermitian.

```lean
theorem PhyslibQuantumOptics.isHermitian_rhoA.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype n]
  (M : Matrix m n ℂ) : (M * M.conjTranspose).IsHermitian
```

### `PhyslibQuantumOptics.rhoAEigenvalues`

Eigenvalues `λₖ ≥ 0` of `ρ_A = M Mᴴ`.

```lean
def PhyslibQuantumOptics.rhoAEigenvalues.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) : m → ℝ
```

Definition:

```lean
noncomputable def rhoAEigenvalues : m → ℝ := (isHermitian_rhoA M).eigenvalues
```

### `PhyslibQuantumOptics.rhoAEigenvalues_nonneg`

```lean
theorem PhyslibQuantumOptics.rhoAEigenvalues_nonneg.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) (k : m) :
  0 ≤ PhyslibQuantumOptics.rhoAEigenvalues M k
```

### `PhyslibQuantumOptics.rotatedCoeff`

`N = Uᴴ M`: rows are `M` expressed in the eigenbasis of `ρ_A`.

```lean
def PhyslibQuantumOptics.rotatedCoeff.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n]
  [DecidableEq m] (M : Matrix m n ℂ) : Matrix m n ℂ
```

Definition:

```lean
noncomputable def rotatedCoeff : Matrix m n ℂ :=
  star ((isHermitian_rhoA M).eigenvectorUnitary : Matrix m m ℂ) * M
```

### `PhyslibQuantumOptics.rotatedCoeff_mul_conjTranspose`

```lean
theorem PhyslibQuantumOptics.rotatedCoeff_mul_conjTranspose.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) :
  PhyslibQuantumOptics.rotatedCoeff M * (PhyslibQuantumOptics.rotatedCoeff M).conjTranspose =
    Matrix.diagonal fun k => ↑(PhyslibQuantumOptics.rhoAEigenvalues M k)
```

### `PhyslibQuantumOptics.rotatedCoeff_row_eq_zero`

```lean
theorem PhyslibQuantumOptics.rotatedCoeff_row_eq_zero.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) (k : m)
  (hk : PhyslibQuantumOptics.rhoAEigenvalues M k = 0) (j : n) :
  PhyslibQuantumOptics.rotatedCoeff M k j = 0
```

Hypotheses:

- `hk : PhyslibQuantumOptics.rhoAEigenvalues M k = 0`

### `PhyslibQuantumOptics.schmidt`

**Schmidt decomposition** of a coefficient matrix, with `sₖ = √λₖ`.

```lean
def PhyslibQuantumOptics.schmidt.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n]
  [DecidableEq m] (M : Matrix m n ℂ) : PhyslibQuantumOptics.SchmidtDecomposition M
```

Definition:

```lean
noncomputable def schmidt : SchmidtDecomposition M where
  U := (isHermitian_rhoA M).eigenvectorUnitary
  s k := Real.sqrt (rhoAEigenvalues M k)
  W := diagonal (fun k => if Real.sqrt (rhoAEigenvalues M k) = 0 then 0
    else ((Real.sqrt (rhoAEigenvalues M k))⁻¹ : ℂ)) * rotatedCoeff M
  s_nonneg k := Real.sqrt_nonneg _
  W_mul_conjTranspose := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatedCoeff M),
      rotatedCoeff_mul_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1; ext k
    have hl := rhoAEigenvalues_nonneg M k
    split_ifs with h
    · simp
    · have hs : (Real.sqrt (rhoAEigenvalues M k) : ℂ) ≠ 0 := by exact_mod_cast h
      have hsq : (rhoAEigenvalues M k : ℂ) = (Real.sqrt (rhoAEigenvalues M k) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hl]
      simp only [Pi.star_apply, Complex.star_def, h, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
      field_simp
      exact hsq
  eq := by
    have hU : ((isHermitian_rhoA M).eigenvectorUnitary : Matrix m m ℂ) *
        star ((isHermitian_rhoA M).eigenvectorUnitary : Matrix m m ℂ) = 1 :=
      Unitary.coe_mul_star_self _
    have hP : diagonal (fun k => (Real.sqrt (rhoAEigenvalues M k) : ℂ)) *
        (diagonal (fun k => if Real.sqrt (rhoAEigenvalues M k) = 0 then 0
          else ((Real.sqrt (rhoAEigenvalues M k))⁻¹ : ℂ)) * rotatedCoeff M) = rotatedCoeff M := by
      rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
      ext k j
      rw [diagonal_mul]
      split_ifs with h
      · rw [Real.sqrt_eq_zero (rhoAEigenvalues_nonneg M k)] at h
        simp [rotatedCoeff_row_eq_zero M k h j]
      · have hs : (Real.sqrt (rhoAEigenvalues M k) : ℂ) ≠ 0 := by exact_mod_cast h
        rw [mul_inv_cancel₀ hs, one_mul]
    rw [Matrix.mul_assoc, hP, rotatedCoeff, ← Matrix.mul_assoc, hU, Matrix.one_mul]
```

### `PhyslibQuantumOptics.schmidt_s_sq`

The Schmidt coefficients squared are the eigenvalues of `ρ_A = M Mᴴ`.

```lean
theorem PhyslibQuantumOptics.schmidt_s_sq.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n]
  [DecidableEq m] (M : Matrix m n ℂ) (k : m) :
  (PhyslibQuantumOptics.schmidt M).s k ^ 2 = PhyslibQuantumOptics.rhoAEigenvalues M k
```

### `PhyslibQuantumOptics.card_schmidt_s_ne_zero`

**Schmidt rank.** The number of nonzero Schmidt coefficients is the rank of `M`.

```lean
theorem PhyslibQuantumOptics.card_schmidt_s_ne_zero.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) :
  Fintype.card { k // (PhyslibQuantumOptics.schmidt M).s k ≠ 0 } = M.rank
```

### `PhyslibQuantumOptics.nonempty_schmidtDecomposition`

Existence of a Schmidt decomposition.

```lean
theorem PhyslibQuantumOptics.nonempty_schmidtDecomposition.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) :
  Nonempty (PhyslibQuantumOptics.SchmidtDecomposition M)
```

### Purity and the effective Schmidt number

### `PhyslibQuantumOptics.trace_sq_conjTranspose_mul_self`

Purity of the two reduced states agree: `Tr((M Mᴴ)²) = Tr((Mᴴ M)²)`.

```lean
theorem PhyslibQuantumOptics.trace_sq_conjTranspose_mul_self.{u_1, u_2} {m : Type u_1} {n : Type u_2}
  [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
  (M.conjTranspose * M * (M.conjTranspose * M)).trace =
    (M * M.conjTranspose * (M * M.conjTranspose)).trace
```

### `PhyslibQuantumOptics.sq_re_trace_le_card_mul`

`(Tr ρ_A)² ≤ card m · Tr(ρ_A²)`, so the effective Schmidt number is at most `card m`.

```lean
theorem PhyslibQuantumOptics.sq_re_trace_le_card_mul.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) :
  (M * M.conjTranspose).trace.re ^ 2 ≤
    ↑(Fintype.card m) * (M * M.conjTranspose * (M * M.conjTranspose)).trace.re
```

### `PhyslibQuantumOptics.sq_re_trace_le_rank_mul`

**Rank bound.** `(Tr ρ)² ≤ rank M · Tr ρ²` for `ρ = M Mᴴ`: Cauchy–Schwarz over the
`rank M` nonzero Schmidt coefficients only. Sharper than `sq_re_trace_le_card_mul`.

```lean
theorem PhyslibQuantumOptics.sq_re_trace_le_rank_mul.{u_1, u_2} {m : Type u_1} {n : Type u_2} [Fintype m]
  [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) :
  (M * M.conjTranspose).trace.re ^ 2 ≤
    ↑M.rank * (M * M.conjTranspose * (M * M.conjTranspose)).trace.re
```
