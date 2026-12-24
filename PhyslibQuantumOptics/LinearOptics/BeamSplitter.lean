/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt

/-!
# Lossless two-port beam splitter

A lossless beam splitter is a `2 × 2` unitary `B` acting on the port label of a photon. It acts
the same way on every internal mode (polarisation, frequency, transverse mode): on one photon with
port amplitudes `(ψ₀, ψ₁) ∈ H × H`, the output amplitude in port `q` is `∑ₚ B q p • ψₚ`.

* `BeamSplitter.T := |B₀₀|²`, `BeamSplitter.R := |B₁₀|²`; `R_add_T` : `R + T = 1`, and
  `normSq_e11 = T`, `normSq_e01 = R` (rows and columns of a unitary are unit vectors).
* `BeamSplitter.cross` : `conj (B₀₀ B₁₁) B₀₁ B₁₀ = - R T` (used for Hong–Ou–Mandel).
* `balanced` : the symmetric 50:50 beam splitter `(1/√2) [[1, 1], [1, -1]]`.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Matrix ComplexConjugate

namespace PhyslibQuantumOptics

/-- A lossless two-port beam splitter: a unitary `2 × 2` matrix on the port label. -/
structure BeamSplitter where
  /-- The unitary acting on the port label. -/
  U : Matrix.unitaryGroup (Fin 2) ℂ

namespace BeamSplitter

variable (B : BeamSplitter)

/-- Matrix entries of a beam splitter. -/
def e (q p : Fin 2) : ℂ := (B.U : Matrix (Fin 2) (Fin 2) ℂ) q p

lemma star_mul_self : star (B.U : Matrix (Fin 2) (Fin 2) ℂ) * B.U = 1 := Unitary.coe_star_mul_self B.U

lemma mul_star_self : (B.U : Matrix (Fin 2) (Fin 2) ℂ) * star B.U = 1 := Unitary.coe_mul_star_self B.U

private lemma col (p p' : Fin 2) :
    conj (B.e 0 p) * B.e 0 p' + conj (B.e 1 p) * B.e 1 p' = if p = p' then 1 else 0 := by
  have := congrFun (congrFun B.star_mul_self p) p'
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
  simpa only [e, Unitary.coe_star, Matrix.star_apply, RCLike.star_def] using this

private lemma row (q q' : Fin 2) :
    B.e q 0 * conj (B.e q' 0) + B.e q 1 * conj (B.e q' 1) = if q = q' then 1 else 0 := by
  have := congrFun (congrFun B.mul_star_self q) q'
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
  simpa only [e, Unitary.coe_star, Matrix.star_apply, RCLike.star_def] using this

/-- Orthogonality of the columns: `conj B₀₀ · B₀₁ + conj B₁₀ · B₁₁ = 0`. -/
lemma col_orth : conj (B.e 0 0) * B.e 0 1 + conj (B.e 1 0) * B.e 1 1 = 0 := by
  simpa using B.col 0 1

/-- Transmissivity `T = |B₀₀|²`. -/
noncomputable def T : ℝ := Complex.normSq (B.e 0 0)

/-- Reflectivity `R = |B₁₀|²`. -/
noncomputable def R : ℝ := Complex.normSq (B.e 1 0)

lemma normSq_col0 : Complex.normSq (B.e 0 0) + Complex.normSq (B.e 1 0) = 1 := by
  have := B.col 0 0
  simp only [ite_true, ← Complex.normSq_eq_conj_mul_self] at this
  exact_mod_cast this

lemma normSq_row0 : Complex.normSq (B.e 0 0) + Complex.normSq (B.e 0 1) = 1 := by
  have := B.row 0 0
  simp only [ite_true, Complex.mul_conj] at this
  exact_mod_cast this

lemma normSq_row1 : Complex.normSq (B.e 1 0) + Complex.normSq (B.e 1 1) = 1 := by
  have := B.row 1 1
  simp only [ite_true, Complex.mul_conj] at this
  exact_mod_cast this

/-- `R + T = 1`. -/
lemma R_add_T : B.R + B.T = 1 := by
  rw [R, T, add_comm]; exact B.normSq_col0

/-- `|B₁₁|² = T`. -/
lemma normSq_e11 : Complex.normSq (B.e 1 1) = B.T := by
  have h1 := B.normSq_col0; have h2 := B.normSq_row1; rw [T]; linarith

/-- `|B₀₁|² = R`. -/
lemma normSq_e01 : Complex.normSq (B.e 0 1) = B.R := by
  have h1 := B.normSq_col0; have h2 := B.normSq_row0; rw [R]; linarith

/-- **Cross term.** `conj (B₀₀ B₁₁) · B₀₁ B₁₀ = - R T`, from orthogonality of the columns. -/
lemma cross : conj (B.e 0 0 * B.e 1 1) * (B.e 0 1 * B.e 1 0) = -((B.R * B.T : ℝ) : ℂ) := by
  have h : conj (B.e 0 0) * B.e 0 1 = -(conj (B.e 1 0) * B.e 1 1) := by
    linear_combination B.col_orth
  calc conj (B.e 0 0 * B.e 1 1) * (B.e 0 1 * B.e 1 0)
      = (conj (B.e 0 0) * B.e 0 1) * (conj (B.e 1 1) * B.e 1 0) := by rw [map_mul]; ring
    _ = -((B.e 1 0 * conj (B.e 1 0)) * (B.e 1 1 * conj (B.e 1 1))) := by rw [h]; ring
    _ = _ := by
      rw [Complex.mul_conj, Complex.mul_conj, B.normSq_e11, R]; push_cast; ring

end BeamSplitter

/-- The balanced (50:50) beam splitter `(1/√2) [[1, 1], [1, -1]]`. -/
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

lemma balanced_e (q p : Fin 2) :
    balanced.e q p = (Real.sqrt 2 : ℂ)⁻¹ * (if q = 1 ∧ p = 1 then -1 else 1) := by
  fin_cases q <;> fin_cases p <;> simp [balanced, BeamSplitter.e]

lemma balanced_T : balanced.T = 1 / 2 := by
  rw [BeamSplitter.T, balanced_e]
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma balanced_R : balanced.R = 1 / 2 := by
  rw [BeamSplitter.R, balanced_e]
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end PhyslibQuantumOptics
