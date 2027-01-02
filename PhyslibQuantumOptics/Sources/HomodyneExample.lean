/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.HomodyneRanks
import PhyslibQuantumMechanics.Nonlocality.CHSHWeights

/-!
# A squeezed source with exactly solvable sign binning

The phase choices give analogue correlations 1/2, 1/2, 1/2 and −1/2.
After the two sign decisions the correlations are ±1/3. Every setting
has two winning cells of probability 1/3 and two losing cells of
probability 1/6.
-/

namespace PhyslibQuantumOptics.Homodyne

open MeasureTheory PhyslibQuantumMechanics CV
open Real (pi sqrt)
noncomputable section

/-- Squeezing with tanh(2r) = 1/√2. -/
def gain : ℝ := Real.log (1 + sqrt 2) / 2

theorem gain_eq : A gain = sqrt 2 ∧ B gain = 1 := by
  have h : (1 + sqrt 2)⁻¹ = sqrt 2 - 1 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [A, B, gain, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), Real.cosh_eq,
    Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 + sqrt 2), h]
  constructor <;> ring

/-- Alice measures position or momentum. -/
def alice (x : Bool) : ℝ := if x then pi/2 else 0

/-- Bob measures the two intermediate phases. -/
def bob (y : Bool) : ℝ := if y then pi/4 else -(pi/4)

theorem analogue (x y : Bool) :
    2 * B gain * Real.cos (alice x + bob y) = if x && y then -A gain else A gain := by
  rw [gain_eq.1, gain_eq.2]
  have hm : pi/2 + -(pi/4) = pi/4 := by ring
  have hp : pi/2 + pi/4 = pi - pi/4 := by ring
  cases x <;> cases y <;> simp [alice, bob, hm, hp, Real.cos_pi_sub, Real.cos_pi_div_four] <;>
    ring

/-- Both arms use the sign bin at each of their two distinct phases. -/
def exampleTable := table gain alice bob signBin signBin

/-- Complete distribution of the sign decisions. -/
theorem example_eq : exampleTable = Fine.isotropic (1/3) := by
  funext x y a b
  dsimp only [exampleTable, table, binned]
  have h := analogue x y
  by_cases hxy : (x && y) = true
  · rw [ite_eq_left hxy] at h
    rw [ranked_neg h]
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num [Fine.isotropic, CHSH.win] at *
  · rw [ite_eq_right hxy] at h
    rw [ranked h]
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num [Fine.isotropic, CHSH.win] at *

theorem example_score : Fine.score exampleTable false false = 4/3 := by
  rw [example_eq, Fine.score_isotropic]
  norm_num

theorem example_game : CHSH.Settings.uniform.game exampleTable = 2/3 := by
  rw [CHSH.Settings.uniform_game (show Fine.Valid exampleTable from valid ..), example_score]
  norm_num

end
end PhyslibQuantumOptics.Homodyne
