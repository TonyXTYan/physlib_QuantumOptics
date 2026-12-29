/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceTest
import PhyslibQuantumMechanics.Nonlocality.NumberLocal
import PhyslibQuantumMechanics.Nonlocality.NumberTwirl

/-!
# Sharing a phase without sharing an entangled reference

Both reference modes undergo the same random phase shift on a finite
grid. This is a classical mixture of products of two normalised local
vectors. The joint signal and reference density then commutes with total
particle number. Every admissible local test has exactly the same law as
at the original pair of phases.

With independent shifts, local number conservation instead forces every
table into the local polytope, for arbitrary number-preserving POVMs.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix NumberSSR
open scoped ComplexOrder

noncomputable section

variable {N M : ℕ}

/-- Joint reference occupation, excluding the one signal particle. -/
def count (p : Port N × Port M) : ℕ := p.1.2.val + p.2.2.val

theorem count_lt (p : Port N × Port M) : count p < N + M + 1 := by
  unfold count
  omega

theorem shifted (φ ψ θ : ℝ) (p : Port N × Port M) :
    ket N M (φ + θ) (ψ + θ) p = ph (count p * θ) * ket N M φ ψ p := by
  simp [ket, count, flat, add_mul, mul_add, ph_add]
  split <;> ring

theorem rotate (N M : ℕ) (φ ψ θ : ℝ) :
    numberRotation count θ * density N M φ ψ * (numberRotation count θ)ᴴ =
    density N M (φ + θ) (ψ + θ) := by
  ext p q
  simp only [numberRotation, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
    density, vecMulVec_apply, Pi.star_apply, shifted, star_mul]
  ring

/-- The same uniformly random angle on both reference modes. -/
def shared (N M : ℕ) (φ ψ : ℝ) := twirl count (N + M + 1) (density N M φ ψ)

/-- Each term supplies one product of local reference vectors. Only the
angle index is shared. The grid is large enough to avoid aliasing. -/
theorem shared_mixture (N M : ℕ) (φ ψ : ℝ) :
    shared N M φ ψ = ((↑(N + M + 1) : ℂ)⁻¹) •
      ∑ j : Fin (N + M + 1), density N M (φ + gridPhase j) (ψ + gridPhase j) := by
  simp only [shared, twirl, rotate]

theorem shared_positive (N M : ℕ) (φ ψ : ℝ) : (shared N M φ ψ).PosSemidef := by
  have h := (density_positive N M φ ψ).hadamard
    ((PosSemidef.one (n := ℕ) (R := ℂ)).submatrix count)
  convert h using 1
  ext p q
  rw [shared, twirl_apply count_lt]
  simp [hadamard_apply, Matrix.one_apply]

theorem shared_trace (N M : ℕ) (φ ψ : ℝ) : (shared N M φ ψ).trace = 1 := by
  rw [← density_trace N M φ ψ]
  simp [trace, shared, twirl_apply count_lt]

private theorem support (φ ψ : ℝ) (p : Port N × Port M) (h : ket N M φ ψ p ≠ 0) :
    total N false p.1 + total M true p.2 = count p + 1 := by
  have e : p.1.1 = p.2.1 := by
    by_contra hn
    simp [ket, hn] at h
  unfold total count
  rw [e]
  cases p.2.1 <;> simp <;> omega

private theorem charge (φ ψ : ℝ) (p q : Port N × Port M) (h : density N M φ ψ p q ≠ 0) :
    (total N false p.1 + total M true p.2 = total N false q.1 + total M true q.2 ↔
      count p = count q) := by
  simp only [density, vecMulVec_apply, Pi.star_apply, ne_eq, mul_eq_zero, star_eq_zero,
    not_or] at h
  rw [support φ ψ p h.1, support φ ψ q h.2, Nat.add_right_cancel_iff]

/-- The complete state respects global particle-number superselection. -/
theorem shared_conserves (N M : ℕ) (φ ψ : ℝ) :
    Commute (number (fun p => total N false p.1 + total M true p.2)) (shared N M φ ψ) := by
  apply commute_iff.mpr
  intro p q h
  rw [shared, twirl_apply count_lt]
  split
  · rename_i he
    exact by_contradiction fun hn => h ((charge φ ψ p q hn).mpr he)
  rfl

/-- Common phase averaging is invisible even to arbitrary allowed tests. -/
theorem shared_table (φ ψ : ℝ) (A : Test (total N false)) (B : Test (total M true)) :
    NumberSSR.table (shared N M φ ψ) A B = NumberSSR.table (density N M φ ψ) A B := by
  rw [← table_dephase, ← table_dephase (density N M φ ψ)]
  congr 1
  ext p q
  simp only [dephase, of_apply, shared, twirl_apply count_lt]
  by_cases hz : density N M φ ψ p q = 0
  · simp [hz]
  split
  · rename_i he
    rw [ite_eq_left ((charge φ ψ p q hz).mp (congrArg₂ (· + ·) he.1 he.2))]
  rfl

/-- Two independently averaged reference phases. -/
def independent (N M : ℕ) (φ ψ : ℝ) :=
  dephase (fun p : Port N => p.2.val) (fun q : Port M => q.2.val) (density N M φ ψ)

theorem independent_twirl_eq (N M : ℕ) (φ ψ : ℝ) :
    twirl (fun p : Port N × Port M => p.1.2.val) (N + 1)
      (twirl (fun p : Port N × Port M => p.2.2.val) (M + 1) (density N M φ ψ)) =
    independent N M φ ψ :=
  independent_twirl (n := fun p : Port N => p.2.val) (m := fun q : Port M => q.2.val)
    (fun p => p.2.isLt) (fun q => q.2.isLt) _

/-- Once the reference occupations are incoherent, distinct signal
occupations also cannot interfere in any legal experiment. -/
theorem independent_local (φ ψ : ℝ) (A : Test (total N false)) (B : Test (total M true)) :
    NumberSSR.table (independent N M φ ψ) A B ∈ Fine.localPolytope := by
  refine local_of_dephase_classical_left
    (dephase_positive _ _ (density_positive ..))
    ((dephase_trace ..).trans (density_trace ..)) A B ?_
  intro p q h
  simp only [dephase, of_apply]
  split_ifs with he hr
  · apply False.elim
    apply h
    refine Prod.ext ?_ (Fin.ext hr.1)
    have e := he.1
    unfold total at e
    have hh := hr.1
    cases hp : p.1.1 <;> cases hq : q.1.1 <;> simp_all
  all_goals rfl

end
end PhyslibQuantumOptics.Reference
