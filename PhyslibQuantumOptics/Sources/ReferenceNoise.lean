/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceAxes

/-!
# Independent phase slips in the references

Before the settings are chosen, each station independently adds π to
its reference phase with a fixed probability. The analysers receive no
flag. Averaging the four Born tables multiplies the transverse contrast
by the product of the two phase biases. A fair flip on either side
gives exactly the statistics of two vacuum references in this test.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Real

noncomputable section

variable (N M : ℕ) (φ ψ : ℝ) (p q : Set.Icc (0 : ℝ) 1) (A B : Bool → ℝ)

/-- Law of the independent binary error at one station. -/
def slip (p : Set.Icc (0 : ℝ) 1) (i : Bool) : ℝ := if i then p.val else 1 - p.val

/-- A phase change by half a turn reverses the sign of every
odd-occupation amplitude. -/
def shift (φ : ℝ) (i : Bool) : ℝ := if i then φ + π else φ

/-- The record without access to either error bit. -/
def noisy : Fine.Table := fun x y a b =>
  ∑ i, ∑ j, slip p i * slip q j * table N M (shift φ i) (shift ψ j) A B x y a b

/-- The surviving cosine of the relative phase, averaged over the errors. -/
def meanCos : ℝ := (1 - 2 * p.val) * (1 - 2 * q.val) * cos (φ - ψ)

theorem meanCos_bound : |meanCos φ ψ p q| ≤ 1 := by
  have h (r : Set.Icc (0 : ℝ) 1) : |1 - 2 * r.val| ≤ 1 := by
    obtain ⟨hl,hu⟩ := r.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [meanCos, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_cos_le_one _)).trans ((mul_le_of_le_one_right (abs_nonneg _) (h q)).trans (h p))

/-- The effective phase is a parameter of the observed law.
The physical phase takes the four pairs of values in `noisy`. -/
theorem noisy_eq :
    noisy N M φ ψ p q A B = table N M (arccos (meanCos φ ψ p q)) 0 A B := by
  obtain ⟨hl,hu⟩ := abs_le.mp (meanCos_bound φ ψ p q)
  funext x y a b
  simp only [noisy, Fintype.sum_bool, probability, contrast, sub_zero, cos_arccos hl hu]
  simp only [slip, shift, Bool.false_eq_true, ↓reduceIte,
    show φ + π - (ψ + π) = φ - ψ by ring, show φ + π - ψ = φ - ψ + π by ring,
    show φ - (ψ + π) = φ - ψ - π by ring, cos_add_pi, cos_sub_pi, meanCos]
  ring

theorem noisy_maximum :
    IsGreatest {s | ∃ A B, |Fine.score (noisy N M φ ψ p q A B) false false| = s}
      (2 * √(1 + (visibility N * visibility M * meanCos φ ψ p q) ^ 2)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (meanCos_bound φ ψ p q)
  simpa only [noisy_eq, contrast, sub_zero, cos_arccos hl hu] using
    maximum N M (arccos (meanCos φ ψ p q)) 0

/-- A fair random sign at just one station removes the full
transverse contribution to all sixteen probabilities. -/
theorem washed (h : p.val = 1/2 ∨ q.val = 1/2) :
    noisy N M φ ψ p q A B = table 0 0 0 0 A B := by
  have hz : meanCos φ ψ p q = 0 := by rcases h with h | h <;> unfold meanCos <;> rw [h] <;> ring
  rw [noisy_eq, hz]
  funext x y a b
  simp [probability, contrast, visibility]

/-- A biased flip can reverse the preferred tilt. Only a fair flip
creates a new obstruction to violation within this family. -/
theorem noisy_all_local_iff :
    (∀ A B, noisy N M φ ψ p q A B ∈ Fine.localPolytope) ↔
      N = 0 ∨ M = 0 ∨ p.val = 1/2 ∨ q.val = 1/2 ∨ cos (φ - ψ) = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (meanCos_bound φ ψ p q)
  have hz (r : ℝ) : 1 - 2 * r = 0 ↔ r = 1/2 := by constructor <;> intro <;> linarith
  simp_rw [noisy_eq]
  rw [all_local_iff, sub_zero, cos_arccos hl hu]
  simp only [meanCos, mul_eq_zero, hz, or_assoc]

end
end PhyslibQuantumOptics.Reference
