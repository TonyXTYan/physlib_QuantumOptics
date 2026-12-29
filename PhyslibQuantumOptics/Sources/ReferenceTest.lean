/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.Circuit
import PhyslibQuantumMechanics.Nonlocality.NumberSSR

/-!
# A finite phase reference for a single delocalised particle

A station has one signal mode with zero or one particle and a reference
mode with at most N particles. The local analyser mixes only states of
the same total occupation. In each two-dimensional sector it measures a
rotated basis. On the two singletons it uses the corresponding column's
probabilities as a local coin. Every trial has a binary outcome.

Alice labels the signal by its occupation and Bob uses the opposite
labels. Equal labels then describe the two branches of one particle,
shared equally between the stations. For fixed phases the two reference
vectors enter as a product. The model assumes ideal sector control.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix Real
open scoped ComplexOrder ComplexConjugate

noncomputable section

/-- Logical signal label and physical reference occupation. -/
abbrev Port (N : ℕ) := Bool × Fin (N + 1)

/-- Total local occupation. Bob reverses the signal labels. -/
def total (N : ℕ) (reverse : Bool) (i : Port N) : ℕ :=
  i.2.val + (if i.1 = reverse then 0 else 1)

/-- A flat superposition of the occupations from zero to N. -/
def flat (N : ℕ) (φ : ℝ) (n : Fin (N + 1)) : ℂ :=
  ((√((N : ℝ) + 1))⁻¹ : ℝ) * ph (n.val * φ)

theorem flat_norm (N : ℕ) (φ : ℝ) (n : Fin (N + 1)) :
    Complex.normSq (flat N φ n) = ((N : ℝ) + 1)⁻¹ := by
  rw [flat, Complex.normSq_mul, normSq_ph, mul_one, Complex.normSq_ofReal,
    ← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem flat_unit (N : ℕ) (φ : ℝ) :
    ∑ n, Complex.normSq (flat N φ n) = 1 := by
  simp [flat_norm, mul_inv_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0)]

/-- The signal is (|01⟩ + |10⟩)/√2 in physical occupations.
Its amplitude multiplies one reference amplitude per station. -/
def ket (N M : ℕ) (φ ψ : ℝ) (i : Port N × Port M) : ℂ :=
  if i.1.1 = i.2.1 then ((√2 / 2 : ℝ) : ℂ) * flat N φ i.1.2 * flat M ψ i.2.2 else 0

/-- Joint signal and reference density at fixed phases. -/
def density (N M : ℕ) (φ ψ : ℝ) := vecMulVec (ket N M φ ψ) (star (ket N M φ ψ))

theorem density_positive (N M : ℕ) (φ ψ : ℝ) : (density N M φ ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem density_trace (N M : ℕ) (φ ψ : ℝ) : (density N M φ ψ).trace = 1 := by
  simp only [density, trace_vecMulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_sum]
  norm_cast
  simp [Fintype.sum_prod_type, ket, Complex.normSq_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum, flat_unit]
  ring

/-- Record the local total and one bit. The analyser row is restricted
to the columns present at that total, including the boundary sectors. -/
def kraus (N : ℕ) (reverse : Bool) (θ : ℝ) (a : Bool) :
    Matrix (Fin (N + 2)) (Port N) ℂ :=
  of fun k i => if k.val = total N reverse i then
    Circuit.analyser θ 0 (Circuit.index a) (Circuit.index i.1) else 0

theorem kraus_effect (N : ℕ) (reverse : Bool) (θ : ℝ) (a : Bool) (i j : Port N) :
    ((kraus N reverse θ a)ᴴ * kraus N reverse θ a) i j =
      if total N reverse i = total N reverse j then
        conj (Circuit.analyser θ 0 (Circuit.index a) (Circuit.index i.1)) *
          Circuit.analyser θ 0 (Circuit.index a) (Circuit.index j.1) else 0 := by
  have hi : total N reverse i < N + 2 := by unfold total; split <;> omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨_, hi⟩ : Fin (N + 2))]
  · simp [kraus, mul_ite]
  · intro k _ hk
    have hn : k.val ≠ total N reverse i := fun he => hk (Fin.ext he)
    simp [kraus, hn]
  · simp

private theorem columns (θ : ℝ) (i j : Bool) :
    ∑ a, conj (Circuit.analyser θ 0 (Circuit.index a) (Circuit.index i)) *
      Circuit.analyser θ 0 (Circuit.index a) (Circuit.index j) =
        if i = j then 1 else 0 := by
  have hu : (Circuit.analyser θ 0)ᴴ * Circuit.analyser θ 0 = 1 :=
    mem_unitaryGroup_iff'.mp ((Circuit.ry (-θ)) * (Circuit.rz (-0))).property
  have h := congrArg (fun K : Circuit.Gate => K (Circuit.index i) (Circuit.index j)) hu
  cases i <;> cases j <;>
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Circuit.index, Fintype.sum_bool,
      Matrix.one_apply, add_comm] using h

/-- A pair of local binary POVMs satisfying the number superselection rule. -/
def test (N : ℕ) (reverse : Bool) (A : Bool → ℝ) : NumberSSR.Test (total N reverse) where
  effect x a := (kraus N reverse (A x) a)ᴴ * kraus N reverse (A x) a
  positive _ _ := posSemidef_conjTranspose_mul_self _
  complete x := by
    ext i j
    simp only [Matrix.sum_apply, kraus_effect, ← Finset.ite_sum_zero, columns, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    rw [ite_eq_right h]
    split
    · apply ite_eq_right
      intro hs
      exact h (Prod.ext hs (Fin.ext (by unfold total at *; grind)))
    · rfl
  conserves _ _ := NumberSSR.commute_iff.mpr fun i j h => by rw [kraus_effect, ite_eq_right h]

end
end PhyslibQuantumOptics.Reference
