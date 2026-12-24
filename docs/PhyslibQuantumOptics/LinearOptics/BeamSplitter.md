# Lossless two-port beam splitter

Module `PhyslibQuantumOptics.LinearOptics.BeamSplitter`, source [`PhyslibQuantumOptics/LinearOptics/BeamSplitter.lean`](../../../PhyslibQuantumOptics/LinearOptics/BeamSplitter.lean).

A lossless beam splitter is a `2 × 2` unitary `B` acting on the port label of a photon. It acts
the same way on every internal mode (polarisation, frequency, transverse mode): on one photon with
port amplitudes `(ψ₀, ψ₁) ∈ H × H`, the output amplitude in port `q` is `∑ₚ B q p • ψₚ`.

* `BeamSplitter.T := |B₀₀|²`, `BeamSplitter.R := |B₁₀|²`; `R_add_T` : `R + T = 1`, and
  `normSq_e11 = T`, `normSq_e01 = R` (rows and columns of a unitary are unit vectors).
* `BeamSplitter.cross` : `conj (B₀₀ B₁₁) B₀₁ B₁₀ = - R T` (used for Hong–Ou–Mandel).
* `balanced` : the symmetric 50:50 beam splitter `(1/√2) [[1, 1], [1, -1]]`.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.BeamSplitter`

A lossless two-port beam splitter: a unitary `2 × 2` matrix on the port label.

```lean
structure PhyslibQuantumOptics.BeamSplitter : Type
```

Definition:

```lean
structure BeamSplitter where
  /-- The unitary acting on the port label. -/
  U : Matrix.unitaryGroup (Fin 2) ℂ
```

### `PhyslibQuantumOptics.BeamSplitter.e`

Matrix entries of a beam splitter.

```lean
def PhyslibQuantumOptics.BeamSplitter.e (B : PhyslibQuantumOptics.BeamSplitter) (q p : Fin 2) : ℂ
```

Definition:

```lean
def e (q p : Fin 2) : ℂ := (B.U : Matrix (Fin 2) (Fin 2) ℂ) q p
```

### `PhyslibQuantumOptics.BeamSplitter.star_mul_self`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.star_mul_self (B : PhyslibQuantumOptics.BeamSplitter) :
  star ↑B.U * ↑B.U = 1
```

### `PhyslibQuantumOptics.BeamSplitter.mul_star_self`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.mul_star_self (B : PhyslibQuantumOptics.BeamSplitter) :
  ↑B.U * ↑(star B.U) = 1
```

### `PhyslibQuantumOptics.BeamSplitter.col_orth`

Orthogonality of the columns: `conj B₀₀ · B₀₁ + conj B₁₀ · B₁₁ = 0`.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.col_orth (B : PhyslibQuantumOptics.BeamSplitter) :
  (starRingEnd ℂ) (B.e 0 0) * B.e 0 1 + (starRingEnd ℂ) (B.e 1 0) * B.e 1 1 = 0
```

### `PhyslibQuantumOptics.BeamSplitter.T`

Transmissivity `T = |B₀₀|²`.

```lean
def PhyslibQuantumOptics.BeamSplitter.T (B : PhyslibQuantumOptics.BeamSplitter) : ℝ
```

Definition:

```lean
noncomputable def T : ℝ := Complex.normSq (B.e 0 0)
```

### `PhyslibQuantumOptics.BeamSplitter.R`

Reflectivity `R = |B₁₀|²`.

```lean
def PhyslibQuantumOptics.BeamSplitter.R (B : PhyslibQuantumOptics.BeamSplitter) : ℝ
```

Definition:

```lean
noncomputable def R : ℝ := Complex.normSq (B.e 1 0)
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_col0`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_col0 (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq (B.e 0 0) + Complex.normSq (B.e 1 0) = 1
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_row0`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_row0 (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq (B.e 0 0) + Complex.normSq (B.e 0 1) = 1
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_row1`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_row1 (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq (B.e 1 0) + Complex.normSq (B.e 1 1) = 1
```

### `PhyslibQuantumOptics.BeamSplitter.R_add_T`

`R + T = 1`.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.R_add_T (B : PhyslibQuantumOptics.BeamSplitter) : B.R + B.T = 1
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_e11`

`|B₁₁|² = T`.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_e11 (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq (B.e 1 1) = B.T
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_e01`

`|B₀₁|² = R`.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_e01 (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq (B.e 0 1) = B.R
```

### `PhyslibQuantumOptics.BeamSplitter.cross`

**Cross term.** `conj (B₀₀ B₁₁) · B₀₁ B₁₀ = - R T`, from orthogonality of the columns.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.cross (B : PhyslibQuantumOptics.BeamSplitter) :
  (starRingEnd ℂ) (B.e 0 0 * B.e 1 1) * (B.e 0 1 * B.e 1 0) = -↑(B.R * B.T)
```

### `PhyslibQuantumOptics.balanced`

The balanced (50:50) beam splitter `(1/√2) [[1, 1], [1, -1]]`.

```lean
def PhyslibQuantumOptics.balanced : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
noncomputable def balanced : BeamSplitter :=
  ⟨⟨(Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      have : Real.sqrt 2 ≠ 0 := by positivity
      exact_mod_cast this
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply] <;>
      field_simp <;> simp only [h2] <;> norm_num⟩⟩
```

### `PhyslibQuantumOptics.balanced_e`

```lean
theorem PhyslibQuantumOptics.balanced_e (q p : Fin 2) :
  PhyslibQuantumOptics.balanced.e q p = (↑√2)⁻¹ * if q = 1 ∧ p = 1 then -1 else 1
```

### `PhyslibQuantumOptics.balanced_T`

```lean
theorem PhyslibQuantumOptics.balanced_T : PhyslibQuantumOptics.balanced.T = 1 / 2
```

### `PhyslibQuantumOptics.balanced_R`

```lean
theorem PhyslibQuantumOptics.balanced_R : PhyslibQuantumOptics.balanced.R = 1 / 2
```
