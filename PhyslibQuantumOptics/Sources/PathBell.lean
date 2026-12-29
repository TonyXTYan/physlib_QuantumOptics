/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PolarisationBell

/-!
# Path Bell pairs in two Mach–Zehnder interferometers

A photon in a superposition of two paths enters each balanced
interferometer. Between its two splitters the second path acquires a
phase. The input pair is Φ⁺ and every output pair is retained.
There is no arrival-time selection.

* `path_cell` derives the complete Born table from both interferometers.
* `path_attains` and `path_bound` give the optimal CHSH score.
* `path_linear` and `path_momentum` match all cells after changing the
  analyser angles or interchanging Bob's ports.

Each optical path is a single mode. The two paths overlap perfectly
at recombination and the splitters have the real Hadamard convention.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open Eberhard Matrix Complex

noncomputable section

/-- A balanced splitter, a differential phase and a second balanced splitter. -/
def interferometer (α : ℝ) : BeamSplitter := cascade balanced (cascade (delay α) balanced)

/-- The two amplitudes at each exit are the sum and difference of the two arms. -/
theorem interferometer_matrix (α : ℝ) :
    ((interferometer α).U : Jones) =
      !![(1 + ph α) / 2, (1 - ph α) / 2; (1 - ph α) / 2, (1 + ph α) / 2] := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interferometer, cascade_matrix, Matrix.mul_apply, Fin.sum_univ_two, balanced,
      delay, ph] <;> field_simp <;> rw [h] <;> ring

/-- The input Φ⁺ has equal amplitudes for paths 00 and 11. -/
def path (A B : Bool → ℝ) : Law :=
  bell .phiPlus (fun x => interferometer (A x)) (fun y => interferometer (B y))

/-- Joint probability at port zero from the sum of the two path amplitudes. -/
theorem path_joint (α β : ℝ) :
    outProb (interferometer α).U (interferometer β).U (pair .phiPlus) 0 0 =
      (1 + Real.cos (α + β)) / 4 := by
  open scoped Kronecker in
  have ha : ((((interferometer α).U : Jones) ⊗ₖ ((interferometer β).U : Jones)) *ᵥ
      pair .phiPlus) (0, 0) =
      (1 + ph (α + β)) * ((Real.sqrt 2 : ℂ)⁻¹ / 2) := by
    rw [interferometer_matrix, interferometer_matrix]
    simp [pair, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, ph_add]
    ring
  have hw : normSq ((Real.sqrt 2 : ℂ)⁻¹ / 2) = 1 / 8 := by
    rw [Complex.normSq_div, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
    norm_num [Complex.normSq_apply]
  rw [outProb, ha, map_mul, hw, normSq_one_add_ph]
  ring

/-- All four probabilities for the two chosen interferometer phases. -/
theorem path_cell (A B : Bool → ℝ) (x y a b : Bool) :
    (path A B).cell x y a b =
      (1 + (if a = b then (1 : ℝ) else -1) * Real.cos (A x + B y)) / 4 :=
  bell_cell .phiPlus (fun x => interferometer (A x)) (fun y => interferometer (B y))
    x y a b (path_joint _ _)

/-- The path parity expectation is the cosine of the sum of phases. -/
theorem path_corr (A B : Bool → ℝ) (x y : Bool) :
    Fine.corr (path A B).cell x y = Real.cos (A x + B y) := by
  simp [Fine.corr, path_cell]
  ring

/-- The signed path score is the CHSH combination of the four cosines. -/
theorem path_score (A B : Bool → ℝ) :
    Fine.score (path A B).cell false false = phaseScore A B := by
  simp only [Fine.score, path_corr, Bool.not_false, phaseScore, bellS]

/-- The absolute score is bounded by 2√2 for every phase choice. -/
theorem path_bound (A B : Bool → ℝ) :
    |Fine.score (path A B).cell false false| ≤ 2 * Real.sqrt 2 := by
  rw [path_score]
  exact phase_bound _ _

/-- The two quadrature pairs with a relative π/4 shift attain 2√2. -/
theorem path_attains : Fine.score (path phaseA phaseB).cell false false = 2 * Real.sqrt 2 := by
  rw [path_score, optimal_phase]

/-- Φ⁺ in H,V has the same law with half-angles and reversed orientation on Bob. -/
theorem path_linear (A B : Bool → ℝ) :
    (path A B).cell = (linear .phiPlus (fun x => A x / 2) (fun y => -B y / 2)).cell := by
  funext x y a b
  rw [path_cell, linear_cell]
  simp only [fringe, angle, show 2 * (A x / 2 - -B y / 2) = A x + B y by ring]

/-- Identical probabilities for the momentum state and ideal Bragg pulses
after including the input phase in Bob's setting and swapping his ports. -/
theorem path_momentum (A B : Bool → ℝ) (δ : ℝ) (x y a b : Bool) :
    (path A B).cell x y a b =
      outProb (splitter (A x)) (splitter (B y + δ)) (momentumPair δ) (port a) (port (!b)) := by
  rw [path_cell, outProb_splitter, show A x + (B y + δ) - δ = A x + B y by ring]
  cases a <;> cases b <;> simp [port] <;> ring

end
end PhyslibQuantumOptics.PhotonCHSH
