/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceTwirl
import PhyslibQuantumOptics.Sources.ReferenceAxes

/-!
# Local compensation of a relative reference phase

Alice may rotate her reference mode by a fixed angle before either
measurement. This control commutes with her total number, including
at the occupation cut-off. The resulting probabilities agree with
a shift of Alice's source phase for every admissible pair of tests.
The angle need not depend on the trial or the shared random phase.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix NumberSSR
open scoped Kronecker ComplexOrder

noncomputable section

private def turn (N : ℕ) (δ : ℝ) :=
  numberRotation (fun i : Port N => i.2.val) δ

/-- Alice rotates only the reference mode and then applies her original
binary measurement. Both settings receive the same phase offset. -/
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

private theorem rotate_left (N M : ℕ) (φ ψ δ : ℝ) :
    let U := turn N δ ⊗ₖ (1 : Matrix (Port M) (Port M) ℂ)
    U * density N M φ ψ * Uᴴ = density N M (φ + δ) ψ := by
  have hu : turn N δ ⊗ₖ (1 : Matrix (Port M) (Port M) ℂ) =
      numberRotation (fun i : Port N × Port M => i.1.2.val) δ := by
    have hid : numberRotation (fun _ : Port M => 0) δ = 1 := by simp [numberRotation]
    rw [turn, ← hid, ← rotation_total]
    rfl
  have hk (p : Port N × Port M) :
      ket N M (φ + δ) ψ p = ph (p.1.2.val * δ) * ket N M φ ψ p := by
    simp only [ket, flat, mul_add, ph_add]
    split <;> ring
  ext p q
  simp only [hu, numberRotation, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
    density, vecMulVec_apply, Pi.star_apply, hk, star_mul]
  ring

/-- Moving the rotation from Alice's effects to the state changes only
her reference phase. This remains true after averaging the common phase. -/
theorem offset_law (N M : ℕ) (φ ψ δ : ℝ) (A : NumberSSR.Test (total N false))
    (B : NumberSSR.Test (total M true)) :
    NumberSSR.table (shared N M φ ψ) (offset N δ A) B =
      NumberSSR.table (density N M (φ + δ) ψ) A B := by
  rw [shared_table, ← rotate_left N M φ ψ δ]
  funext x y a b
  simp only [NumberSSR.table, offset]
  have he : ((turn N δ)ᴴ * A.effect x a * turn N δ) ⊗ₖ B.effect y b =
      (turn N δ ⊗ₖ (1 : Matrix (Port M) (Port M) ℂ))ᴴ *
        (A.effect x a ⊗ₖ B.effect y b) * (turn N δ ⊗ₖ (1 : Matrix (Port M) (Port M) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [he, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- The full table for the rotated finite-reference analysers. -/
theorem offset_table (N M : ℕ) (φ ψ δ : ℝ) (A B : Bool → ℝ) :
    NumberSSR.table (shared N M φ ψ) (offset N δ (test N false A)) (test M true B) =
      table N M (φ + δ) ψ A B :=
  offset_law N M φ ψ δ _ _

end
end PhyslibQuantumOptics.Reference
