/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.QuantumInfo.Schmidt
import QuantumInfo.States.Mixed.MState

/-!
# Effective Schmidt number of a pure bipartite state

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
-/

open Matrix

namespace PhyslibQuantumOptics

variable {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

/-- Coefficient matrix `M i j = ψ (i, j)` of a bipartite ket. -/
def coeffMatrix (ψ : Ket (d₁ × d₂)) : Matrix d₁ d₂ ℂ := Matrix.of fun i j => ψ (i, j)

variable (ψ : Ket (d₁ × d₂))

/-- The reduced state of the first factor is `M Mᴴ`. -/
theorem traceRight_pure_m : (MState.pure ψ).traceRight.m = coeffMatrix ψ * (coeffMatrix ψ)ᴴ := by
  ext i i'
  change ∑ k, (MState.pure ψ).m (i, k) (i', k) = _
  simp only [MState.pure_apply, Matrix.mul_apply, conjTranspose_apply, coeffMatrix, of_apply,
    Complex.star_def]

/-- The reduced state of the second factor is `(Mᴴ M)ᵀ`. -/
theorem traceLeft_pure_m :
    (MState.pure ψ).traceLeft.m = ((coeffMatrix ψ)ᴴ * coeffMatrix ψ)ᵀ := by
  ext j j'
  change ∑ k, (MState.pure ψ).m (k, j) (k, j') = _
  simp only [MState.pure_apply, transpose_apply, Matrix.mul_apply, conjTranspose_apply,
    coeffMatrix, of_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq d₁] [DecidableEq d₂] in
theorem purity_eq_re_trace {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (ρ.purity : ℝ) = (ρ.m * ρ.m).trace.re := rfl

theorem trace_coeffMatrix_mul_conjTranspose :
    (coeffMatrix ψ * (coeffMatrix ψ)ᴴ).trace = 1 := by
  rw [← traceRight_pure_m]; exact MState.tr' _

theorem purity_traceRight_pure :
    ((MState.pure ψ).traceRight.purity : ℝ) =
      (coeffMatrix ψ * (coeffMatrix ψ)ᴴ * (coeffMatrix ψ * (coeffMatrix ψ)ᴴ)).trace.re := by
  rw [purity_eq_re_trace, traceRight_pure_m]

/-- Both reduced states of a pure state have the same purity. -/
theorem purity_traceLeft_pure :
    ((MState.pure ψ).traceLeft.purity : ℝ) = ((MState.pure ψ).traceRight.purity : ℝ) := by
  rw [purity_eq_re_trace, traceLeft_pure_m, ← transpose_mul, trace_transpose,
    trace_sq_conjTranspose_mul_self, purity_traceRight_pure]

/-- **Effective Schmidt number** `K = 1 / Tr(ρ_A²)` of a pure bipartite state (the participation
ratio of the Schmidt weights). Not the integer Terhal–Horodecki Schmidt number; see the module
docstring. -/
noncomputable def effectiveSchmidtNumber : ℝ := 1 / ((MState.pure ψ).traceRight.purity : ℝ)

/-- Schmidt coefficients of a normalised state satisfy `∑ₖ sₖ² = 1`. -/
theorem SchmidtDecomposition.sum_sq (D : SchmidtDecomposition (coeffMatrix ψ)) :
    ∑ k, D.s k ^ 2 = 1 := by
  have h := D.trace_mul_conjTranspose
  rw [trace_coeffMatrix_mul_conjTranspose] at h
  exact_mod_cast h.symm

/-- **`K = 1 / ∑ₖ sₖ⁴`** for every Schmidt decomposition of `ψ`. -/
theorem effectiveSchmidtNumber_eq (D : SchmidtDecomposition (coeffMatrix ψ)) :
    effectiveSchmidtNumber ψ = 1 / ∑ k, D.s k ^ 4 := by
  rw [effectiveSchmidtNumber, purity_traceRight_pure, D.trace_sq_mul_conjTranspose]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- `K` computed from either reduced state. -/
theorem effectiveSchmidtNumber_eq_traceLeft :
    effectiveSchmidtNumber ψ = 1 / ((MState.pure ψ).traceLeft.purity : ℝ) := by
  rw [effectiveSchmidtNumber, purity_traceLeft_pure]

theorem one_le_card_mul_purity :
    1 ≤ (Fintype.card d₁ : ℝ) * ((MState.pure ψ).traceRight.purity : ℝ) := by
  have := sq_re_trace_le_card_mul (coeffMatrix ψ)
  rwa [trace_coeffMatrix_mul_conjTranspose, ← purity_traceRight_pure, Complex.one_re,
    one_pow] at this

theorem one_le_card_right_mul_purity :
    1 ≤ (Fintype.card d₂ : ℝ) * ((MState.pure ψ).traceRight.purity : ℝ) := by
  have := sq_re_trace_le_card_mul (coeffMatrix ψ)ᵀ
  have h1 : (coeffMatrix ψ)ᵀ * ((coeffMatrix ψ)ᵀ)ᴴ = ((coeffMatrix ψ)ᴴ * coeffMatrix ψ)ᵀ := by
    rw [transpose_mul]; rfl
  rw [h1, ← transpose_mul, trace_transpose, trace_transpose, trace_sq_conjTranspose_mul_self,
    trace_mul_comm, trace_coeffMatrix_mul_conjTranspose, ← purity_traceRight_pure,
    Complex.one_re, one_pow] at this
  exact this

theorem purity_traceRight_pos : 0 < ((MState.pure ψ).traceRight.purity : ℝ) := by
  have h := one_le_card_mul_purity ψ
  by_contra hp
  push Not at hp
  have : (Fintype.card d₁ : ℝ) * ((MState.pure ψ).traceRight.purity : ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp
  linarith

/-- `K ≥ 1`. -/
theorem one_le_effectiveSchmidtNumber : 1 ≤ effectiveSchmidtNumber ψ := by
  rw [effectiveSchmidtNumber, le_div_iff₀ (purity_traceRight_pos ψ), one_mul]
  exact ((MState.pure ψ).traceRight.purity).2.2

/-- `K ≤ card d₁`. -/
theorem effectiveSchmidtNumber_le_card_left : effectiveSchmidtNumber ψ ≤ Fintype.card d₁ := by
  rw [effectiveSchmidtNumber, div_le_iff₀ (purity_traceRight_pos ψ)]
  exact one_le_card_mul_purity ψ

/-- `K ≤ card d₂`. -/
theorem effectiveSchmidtNumber_le_card_right : effectiveSchmidtNumber ψ ≤ Fintype.card d₂ := by
  rw [effectiveSchmidtNumber, div_le_iff₀ (purity_traceRight_pos ψ)]
  exact one_le_card_right_mul_purity ψ

/-- **`K ≤` Schmidt rank.** At most `rank M` Schmidt weights are nonzero, so by Cauchy–Schwarz
over them `1 = (∑ sₖ²)² ≤ rank M · ∑ sₖ⁴`. -/
theorem effectiveSchmidtNumber_le_rank : effectiveSchmidtNumber ψ ≤ (coeffMatrix ψ).rank := by
  rw [effectiveSchmidtNumber, div_le_iff₀ (purity_traceRight_pos ψ)]
  have := sq_re_trace_le_rank_mul (coeffMatrix ψ)
  rwa [trace_coeffMatrix_mul_conjTranspose, ← purity_traceRight_pure, Complex.one_re,
    one_pow] at this

/-- **`K = 1` iff the pure state is separable** (a product state). -/
theorem effectiveSchmidtNumber_eq_one_iff :
    effectiveSchmidtNumber ψ = 1 ↔ MState.IsSeparable (MState.pure ψ) := by
  rw [MState.pure_separable_iff_traceLeft_pure, effectiveSchmidtNumber_eq_traceLeft]
  have hpos : 0 < ((MState.pure ψ).traceLeft.purity : ℝ) := by
    rw [purity_traceLeft_pure]; exact purity_traceRight_pos ψ
  rw [div_eq_one_iff_eq hpos.ne']
  have := MState.pure_iff_purity_one (MState.pure ψ).traceLeft
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := this.2 (Subtype.ext h.symm)
    exact ⟨φ, hφ.symm⟩
  · rintro ⟨φ, hφ⟩
    have := congrArg Subtype.val (this.1 ⟨φ, hφ.symm⟩)
    exact this.symm
end PhyslibQuantumOptics
