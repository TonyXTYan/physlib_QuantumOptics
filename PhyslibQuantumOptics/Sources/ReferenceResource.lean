/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceTwirl
import PhyslibQuantumMechanics.Nonlocality.ActivationNoise

/-!
# Relative phase as a resource for a single shared particle

A random relative phase with any finite distribution precedes the
common phase average. No phase label reaches either analyser. If the
first circular moment is zero, all legal local measurements are
classical on this state. Even a phase law with large higher moments
then gives no access to the one-particle coherence.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Bragg Matrix NumberSSR
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] (X : Activation.PhaseLaw ι)

/-- A mixture over the relative phase, with each component globally invariant. -/
def resource (N M : ℕ) :=
  ∑ i, X.mass i • shared N M (X.phase i) 0

theorem resource_positive (N M : ℕ) : (resource X N M).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun i _ =>
    ((shared_positive N M (X.phase i) 0).smul (X.nonneg i)).nonneg

theorem resource_trace (N M : ℕ) : (resource X N M).trace = 1 := by
  simp [resource, trace_sum, trace_smul, shared_trace, Complex.real_smul, ← Complex.ofReal_sum,
    X.total]

theorem resource_conserves (N M : ℕ) :
    Commute (number (fun p => total N false p.1 + total M true p.2)) (resource X N M) := by
  apply commute_iff.mpr
  intro p q h
  simp only [resource, Matrix.sum_apply, Matrix.smul_apply,
    commute_iff.mp (shared_conserves N M _ _) p q h, smul_zero, Finset.sum_const_zero]

variable {N M : ℕ}

private theorem ket_phase (φ : ℝ) (p : Port N × Port M) :
    ket N M φ 0 p = ph (p.1.2.val * φ) * ket N M 0 0 p := by
  simp [ket, flat]
  split <;> ring

private theorem adjacent (p q : Port N × Port M) (h : p.1.2.val = q.1.2.val + 1) (φ : ℝ) :
    shared N M φ 0 p q = ph φ * shared N M 0 0 p q := by
  simp only [shared, twirl_apply count_lt, density, vecMulVec_apply, Pi.star_apply]
  split
  · rw [ket_phase φ p, ket_phase φ q, star_mul, h]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ph_add, Complex.star_def, conj_ph]
    linear_combination ph φ * ket N M 0 0 p * (starRingEnd ℂ) (ket N M 0 0 q) *
      ph_mul_neg (q.1.2.val * φ)
  simp

private theorem adjacent_vanish (p q : Port N × Port M)
    (h : p.1.2.val = q.1.2.val + 1) (hz : X.mean = 0) :
    resource X N M p q = 0 := by
  simp only [resource, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  have e (i : ι) := adjacent p q h (X.phase i)
  simp only [e, ← mul_assoc, ← Finset.sum_mul]
  change X.mean * _ = 0
  rw [hz, zero_mul]

private theorem matched (p q : Port N × Port M) (h : resource X N M p q ≠ 0) :
    p.1.1 = p.2.1 ∧ q.1.1 = q.2.1 := by
  by_contra! hn
  apply h
  simp only [resource, Matrix.sum_apply, Matrix.smul_apply, shared, twirl_apply count_lt]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hp : p.1.1 = p.2.1
  · simp [density, vecMulVec_apply, ket, hn hp]
  · simp [density, vecMulVec_apply, ket, hp]

/-- A missing reference or zero first moment removes every off-diagonal
entry that could contribute under local number conservation. -/
theorem resource_local (hz : N = 0 ∨ M = 0 ∨ X.mean = 0)
    (A : Test (total N false)) (B : Test (total M true)) :
    NumberSSR.table (resource X N M) A B ∈ Fine.localPolytope := by
  refine local_of_dephase_classical_left (resource_positive X N M) (resource_trace X N M)
    A B ?_
  intro p q h
  simp only [dephase, of_apply]
  split
  · rename_i he
    by_contra hρ
    obtain ⟨hp,hq⟩ := matched X p q hρ
    have hn : p.1.1 ≠ q.1.1 := by
      intro e
      apply h
      refine Prod.ext e (Fin.ext ?_)
      have g := he.1
      unfold total at g
      rw [e] at g
      omega
    unfold total at he
    rw [← hp, ← hq] at he
    have hab : p.1.2.val = q.1.2.val + 1 ∨ q.1.2.val = p.1.2.val + 1 := by
      cases e : p.1.1 <;> cases f : q.1.1 <;> simp [e,f] at hn he <;> omega
    have hm : X.mean = 0 := by
      rcases hz with hz|hz|hz
      · omega
      · cases e : p.1.1 <;> cases f : q.1.1 <;> simp [e,f] at hn he <;> omega
      exact hz
    apply hρ
    rcases hab with ha|ha
    · exact adjacent_vanish X p q ha hm
    · rw [← (resource_positive X N M).isHermitian.apply, adjacent_vanish X q p ha hm, star_zero]
  rfl

end
end PhyslibQuantumOptics.Reference
