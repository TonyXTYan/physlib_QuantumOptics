/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Chebyshev

/-!
# Schmidt decomposition (matrix form)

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
-/

open Matrix
open scoped ComplexOrder

namespace PhyslibQuantumOptics

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- A Schmidt decomposition `M = U * diagonal s * W` of a coefficient matrix `M`. -/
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

namespace SchmidtDecomposition

variable {M : Matrix m n ℂ} (D : SchmidtDecomposition M)

/-- Entrywise form: `M i j = ∑ₖ sₖ U i k W k j`, i.e. `ψ = ∑ₖ sₖ |uₖ⟩|wₖ⟩`. -/
theorem apply (i : m) (j : n) :
    M i j = ∑ k, (D.s k : ℂ) * (D.U : Matrix m m ℂ) i k * D.W k j := by
  conv_lhs => rw [D.eq]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal]
  ring

/-- Orthonormality of the second-factor Schmidt vectors on the support of `s`. -/
theorem W_orthonormal (k l : m) (hk : D.s k ≠ 0) :
    ∑ j, D.W k j * star (D.W l j) = if k = l then 1 else 0 := by
  have := congrFun (congrFun D.W_mul_conjTranspose k) l
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] at this
  rw [this]
  split_ifs <;> simp_all

/-- Rows of `W` vanish off the support of `s`. -/
theorem W_eq_zero (k : m) (hk : D.s k = 0) (j : n) : D.W k j = 0 := by
  have h := congrFun (congrFun D.W_mul_conjTranspose k) k
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_eq, hk, ite_true] at h
  have h' : (fun j => D.W k j) ⬝ᵥ star (fun j => D.W k j) = 0 := by
    simpa [dotProduct] using h
  exact congrFun (dotProduct_self_star_eq_zero.1 h') j

/-- **Invariance.** For every Schmidt decomposition, `M Mᴴ = U diag(s²) Uᴴ`. -/
theorem mul_conjTranspose :
    M * Mᴴ = (D.U : Matrix m m ℂ) * diagonal (fun k => ((D.s k ^ 2 : ℝ) : ℂ)) *
      star (D.U : Matrix m m ℂ) := by
  have hS : (diagonal fun k => (D.s k : ℂ))ᴴ = diagonal fun k => (D.s k : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1
  conv_lhs => rw [D.eq]
  rw [conjTranspose_mul, conjTranspose_mul, hS, star_eq_conjTranspose]
  calc _ = (D.U : Matrix m m ℂ) * (diagonal (fun k => (D.s k : ℂ)) * (D.W * D.Wᴴ) *
        diagonal (fun k => (D.s k : ℂ))) * (D.U : Matrix m m ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [D.W_mul_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      congr 1
      funext k
      split_ifs with h <;> simp [h, sq]

/-- `Tr(M Mᴴ) = ∑ sₖ²` (the squared norm of the state). -/
theorem trace_mul_conjTranspose : (M * Mᴴ).trace = ∑ k, ((D.s k ^ 2 : ℝ) : ℂ) := by
  rw [D.mul_conjTranspose, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    trace_diagonal]

/-- `Tr((M Mᴴ)²) = ∑ sₖ⁴`: the purity of the reduced state, in terms of Schmidt coefficients. -/
theorem trace_sq_mul_conjTranspose :
    (M * Mᴴ * (M * Mᴴ)).trace = ∑ k, ((D.s k ^ 4 : ℝ) : ℂ) := by
  rw [D.mul_conjTranspose]
  have hU : star (D.U : Matrix m m ℂ) * (D.U : Matrix m m ℂ) = 1 := Unitary.coe_star_mul_self D.U
  calc _ = ((D.U : Matrix m m ℂ) * (diagonal (fun k => ((D.s k ^ 2 : ℝ) : ℂ)) *
          (star (D.U : Matrix m m ℂ) * (D.U : Matrix m m ℂ)) *
          diagonal (fun k => ((D.s k ^ 2 : ℝ) : ℂ))) * star (D.U : Matrix m m ℂ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU, Matrix.mul_one, diagonal_mul_diagonal, trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, trace_diagonal]
      congr 1; ext k; push_cast; ring

/-- **Schmidt rank.** In *any* Schmidt decomposition, the number of nonzero coefficients is
`rank M`: `M Mᴴ = U diag(s²) Uᴴ` with `U` unitary, so `rank M = rank (M Mᴴ) = #{k | s k ≠ 0}`. -/
theorem card_s_ne_zero : Fintype.card {k // D.s k ≠ 0} = M.rank := by
  classical
  have hU : IsUnit (D.U : Matrix m m ℂ).det :=
    isUnit_det_of_left_inverse (Unitary.coe_star_mul_self D.U)
  have hU' : IsUnit (star (D.U : Matrix m m ℂ)).det :=
    isUnit_det_of_left_inverse (Unitary.coe_mul_star_self D.U)
  rw [← rank_self_mul_conjTranspose, D.mul_conjTranspose, rank_mul_eq_left_of_isUnit_det _ _ hU',
    rank_mul_eq_right_of_isUnit_det _ _ hU, rank_diagonal]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  simp

end SchmidtDecomposition

section construction

variable (M : Matrix m n ℂ)

omit [Fintype m] [DecidableEq m] in
/-- The reduced state `ρ_A = M Mᴴ` is Hermitian. -/
theorem isHermitian_rhoA : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M

/-- Eigenvalues `λₖ ≥ 0` of `ρ_A = M Mᴴ`. -/
noncomputable def rhoAEigenvalues : m → ℝ := (isHermitian_rhoA M).eigenvalues

theorem rhoAEigenvalues_nonneg (k : m) : 0 ≤ rhoAEigenvalues M k :=
  PosSemidef.eigenvalues_nonneg (posSemidef_self_mul_conjTranspose M) k

/-- `N = Uᴴ M`: rows are `M` expressed in the eigenbasis of `ρ_A`. -/
noncomputable def rotatedCoeff : Matrix m n ℂ :=
  star ((isHermitian_rhoA M).eigenvectorUnitary : Matrix m m ℂ) * M

theorem rotatedCoeff_mul_conjTranspose :
    rotatedCoeff M * (rotatedCoeff M)ᴴ = diagonal fun k => (rhoAEigenvalues M k : ℂ) := by
  have h := (isHermitian_rhoA M).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [rotatedCoeff, conjTranspose_mul, ← star_eq_conjTranspose, star_star]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h]
  rfl

theorem rotatedCoeff_row_eq_zero (k : m) (hk : rhoAEigenvalues M k = 0) (j : n) :
    rotatedCoeff M k j = 0 := by
  have h := congrFun (congrFun (rotatedCoeff_mul_conjTranspose M) k) k
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_eq, hk, Complex.ofReal_zero] at h
  have h' : (fun j => rotatedCoeff M k j) ⬝ᵥ star (fun j => rotatedCoeff M k j) = 0 := by
    simpa [dotProduct] using h
  exact congrFun (dotProduct_self_star_eq_zero.1 h') j

/-- **Schmidt decomposition** of a coefficient matrix, with `sₖ = √λₖ`. -/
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

/-- The Schmidt coefficients squared are the eigenvalues of `ρ_A = M Mᴴ`. -/
theorem schmidt_s_sq (k : m) : (schmidt M).s k ^ 2 = rhoAEigenvalues M k :=
  Real.sq_sqrt (rhoAEigenvalues_nonneg M k)

/-- **Schmidt rank.** The number of nonzero Schmidt coefficients is the rank of `M`. -/
theorem card_schmidt_s_ne_zero : Fintype.card {k // (schmidt M).s k ≠ 0} = M.rank :=
  (schmidt M).card_s_ne_zero

/-- Existence of a Schmidt decomposition. -/
theorem nonempty_schmidtDecomposition : Nonempty (SchmidtDecomposition M) := ⟨schmidt M⟩

end construction

/-! ### Purity and the effective Schmidt number -/

section purity

variable (M : Matrix m n ℂ)

omit [DecidableEq m] in
/-- Purity of the two reduced states agree: `Tr((M Mᴴ)²) = Tr((Mᴴ M)²)`. -/
theorem trace_sq_conjTranspose_mul_self :
    (Mᴴ * M * (Mᴴ * M)).trace = (M * Mᴴ * (M * Mᴴ)).trace := by
  rw [show Mᴴ * M * (Mᴴ * M) = Mᴴ * (M * Mᴴ * M) by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `(Tr ρ_A)² ≤ card m · Tr(ρ_A²)`, so the effective Schmidt number is at most `card m`. -/
theorem sq_re_trace_le_card_mul :
    (M * Mᴴ).trace.re ^ 2 ≤ Fintype.card m * (M * Mᴴ * (M * Mᴴ)).trace.re := by
  have D := schmidt M
  rw [D.trace_mul_conjTranspose, D.trace_sq_mul_conjTranspose]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => D.s k ^ 2)
  simpa [← pow_mul] using this

/-- **Rank bound.** `(Tr ρ)² ≤ rank M · Tr ρ²` for `ρ = M Mᴴ`: Cauchy–Schwarz over the
`rank M` nonzero Schmidt coefficients only. Sharper than `sq_re_trace_le_card_mul`. -/
theorem sq_re_trace_le_rank_mul :
    (M * Mᴴ).trace.re ^ 2 ≤ M.rank * (M * Mᴴ * (M * Mᴴ)).trace.re := by
  classical
  have D := schmidt M
  rw [D.trace_mul_conjTranspose, D.trace_sq_mul_conjTranspose, ← D.card_s_ne_zero]
  simp only [Complex.re_sum, Complex.ofReal_re]
  set S := Finset.univ.filter fun k => D.s k ≠ 0
  have h2 : ∑ k, D.s k ^ 2 = ∑ k ∈ S, D.s k ^ 2 :=
    (Finset.sum_filter_of_ne fun k _ hk => by simpa using hk).symm
  have h4 : ∑ k, D.s k ^ 4 = ∑ k ∈ S, D.s k ^ 4 :=
    (Finset.sum_filter_of_ne fun k _ hk => by simpa using hk).symm
  have hc : (Fintype.card {k // D.s k ≠ 0} : ℝ) = S.card := by
    rw [Fintype.card_subtype]
  rw [h2, h4, hc]
  have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun k => D.s k ^ 2)
  simp only [← pow_mul] at this
  exact this

end purity

end PhyslibQuantumOptics
