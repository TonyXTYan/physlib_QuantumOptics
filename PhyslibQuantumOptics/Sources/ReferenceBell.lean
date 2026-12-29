/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceTest

/-!
# Born probabilities with two finite phase references

Compress each number-preserving POVM between the corresponding reference
vectors. The diagonal terms see all N + 1 occupations, whereas exactly N
adjacent pairs can interfere. The visibility is therefore N/(N + 1)
per station. Both extremes of the number distribution are included.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix Real
open scoped ComplexConjugate Kronecker

noncomputable section

/-- A single reference's transverse visibility. -/
def visibility (N : ℕ) : ℝ := (N : ℝ) / (N + 1)

/-- Signed transverse contrast in the two fixed real measurement planes. -/
def contrast (N M : ℕ) (φ ψ : ℝ) : ℝ := visibility N * visibility M * cos (φ - ψ)

/-- Reference overlap for a pair of signal labels at equal local total. -/
def overlap (N : ℕ) (reverse : Bool) (φ : ℝ) (i j : Bool) : ℂ :=
  ∑ n : Fin (N + 1), ∑ m : Fin (N + 1),
    if total N reverse (i,n) = total N reverse (j,m) then
      flat N φ n * conj (flat N φ m) else 0

theorem overlap_diag (N : ℕ) (r : Bool) (φ : ℝ) (i : Bool) : overlap N r φ i i = 1 := by
  simp [overlap, total, ← Fin.ext_iff, Complex.mul_conj, ← Complex.ofReal_sum, flat_unit]

theorem overlap_conj (N : ℕ) (r : Bool) (φ : ℝ) (i j : Bool) :
    overlap N r φ j i = conj (overlap N r φ i j) := by
  unfold overlap
  rw [Finset.sum_comm]
  simp [eq_comm, mul_comm, apply_ite (conj)]

private theorem adjacent (N : ℕ) (φ : ℝ) (n : Fin N) :
    flat N φ n.succ * conj (flat N φ n.castSucc) =
      (((N : ℝ) + 1)⁻¹ : ℝ) * ph φ := by
  have h : flat N φ n.succ = flat N φ n.castSucc * ph φ := by
    simp [flat, add_mul, ph_add, mul_assoc]
  rw [h, mul_right_comm, Complex.mul_conj, flat_norm]

/-- Only neighbours survive, and each contributes the same phase. -/
theorem overlap_step (N : ℕ) (r : Bool) (φ : ℝ) :
    overlap N r φ r (!r) = visibility N * ph φ := by
  unfold overlap
  rw [Fin.sum_univ_succ]
  have h (n : Fin N) (m : Fin (N+1)) : n.val = m.val ↔ n.castSucc = m := by rw [Fin.ext_iff]; rfl
  simp [total, h, adjacent, visibility, div_eq_mul_inv, mul_assoc]

/-- Row i, column j in the density-matrix contraction order. -/
def reduced (N : ℕ) (φ : ℝ) (X : Matrix (Port N) (Port N) ℂ) (i j : Bool) : ℂ :=
  ∑ n, ∑ m, flat N φ n * conj (flat N φ m) * X (j,m) (i,n)

theorem reduce_test (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ) (x a i j : Bool) :
    reduced N φ ((test N r A).effect x a) i j =
      overlap N r φ i j *
        (Circuit.analyser (A x) 0 (Circuit.index a) (Circuit.index i) *
          conj (Circuit.analyser (A x) 0 (Circuit.index a) (Circuit.index j))) := by
  simp only [test, reduced, kraus_effect, overlap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [eq_comm (a := total N r (j,m))]
  split <;> ring

private theorem factor (N M : ℕ) (φ ψ : ℝ)
    (X : Matrix (Port N) (Port N) ℂ) (Y : Matrix (Port M) (Port M) ℂ) :
    (density N M φ ψ * (X ⊗ₖ Y)).trace =
      (1/2 : ℂ) * ∑ i : Bool, ∑ j : Bool, reduced N φ X i j * reduced M ψ Y i j := by
  simp only [density, trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, Complex.star_def, kroneckerMap_apply, Fintype.sum_prod_type]
  simp only [ket, apply_ite (conj), map_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [reduced, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  have h : (↑(√2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, Bell.half_sq]
    norm_num
  rw [map_mul, map_mul, Complex.conj_ofReal]
  linear_combination flat N φ n * flat M ψ p * conj (flat N φ m) * conj (flat M ψ q) *
    X (j,m) (i,n) * Y (j,q) (i,p) * h

/-- Every occupation contributes to the diagonal, including the
singleton sectors at zero and N + 1. -/
theorem reduced_diag (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ) (x a i : Bool) :
    reduced N φ ((test N r A).effect x a) i i =
      ((1 + Circuit.sign i * Circuit.sign a * cos (A x)) / 2 : ℝ) := by
  rw [reduce_test, overlap_diag, one_mul, Complex.mul_conj]
  have h := Circuit.row_analyser (A x) 0 a
  cases i
  · simpa [Circuit.row, Circuit.index, Circuit.sign] using
      congrArg (fun E => (E.d₀ : ℂ)) h
  · cases a <;> simpa [Circuit.row, Circuit.index, Circuit.sign, sub_eq_add_neg] using
      congrArg (fun E => (E.d₁ : ℂ)) h

/-- The transverse entry acquires one unit of the reference phase
and the overlap of neighbouring occupations. -/
theorem reduced_cross (N : ℕ) (r : Bool) (φ : ℝ) (A : Bool → ℝ) (x a i : Bool) :
    reduced N φ ((test N r A).effect x a) i (!i) =
      ((visibility N * (Circuit.sign a * sin (A x) / 2) : ℝ) : ℂ) *
      ph (if i = r then φ else -φ) := by
  have ho : overlap N r φ i (!i) = visibility N * ph (if i = r then φ else -φ) := by
    by_cases hi : i = r
    · subst i
      simp [overlap_step]
    · have he : i = !r := by cases i <;> cases r <;> simp_all
      subst i
      rw [Bool.not_not, overlap_conj, overlap_step]
      simp [conj_ph]
  have hc := congrArg Circuit.Effect.cross (Circuit.row_analyser (A x) 0 a)
  change Circuit.analyser (A x) 0 (Circuit.index a) 0 *
    conj (Circuit.analyser (A x) 0 (Circuit.index a) 1) =
      ((Circuit.sign a * sin (A x) / 2 : ℝ) : ℂ) * ph 0 at hc
  rw [ph_zero, mul_one] at hc
  rw [reduce_test, ho, Complex.ofReal_mul, mul_right_comm]
  have hc' := congrArg (conj) hc
  rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm] at hc'
  cases i
  · rw [← hc]; rfl
  · rw [← hc']; rfl

/-- Born table for a single particle and the two product references. -/
def table (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (density N M φ ψ) (test N false A) (test M true B)

/-- The entire binary law, with fair marginals and no discarded sectors. -/
theorem probability (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ) (x y a b : Bool) :
    table N M φ ψ A B x y a b =
      (1 + Circuit.sign a * Circuit.sign b * (cos (A x) * cos (B y) +
        contrast N M φ ψ * sin (A x) * sin (B y))) / 4 := by
  rw [table, NumberSSR.table, factor]
  simp only [Fintype.sum_bool, reduced_diag]
  have ht := reduced_cross N false φ A x a true
  have hf := reduced_cross N false φ A x a false
  have kt := reduced_cross M true ψ B y b true
  have kf := reduced_cross M true ψ B y b false
  simp only [Bool.not_false, Bool.not_true] at ht hf kt kf
  rw [ht, hf, kt, kf]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [mul_mul_mul_comm _ (ph (-φ)), mul_mul_mul_comm _ (ph φ),
    ← ph_add, ← ph_add, show -φ + ψ = -(φ - ψ) by ring, ← sub_eq_add_neg]
  simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_im, Complex.add_im, ph_re, cos_neg, contrast,
    show Circuit.sign true = -1 by rfl, show Circuit.sign false = 1 by rfl]
  norm_num
  ring

end
end PhyslibQuantumOptics.Reference
