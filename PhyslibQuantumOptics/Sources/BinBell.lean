/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PhotonBudget
import PhyslibQuantumOptics.Sources.PhotonThreshold

/-!
# Deterministic analysis of time and frequency bins

A coherent pair occupies early–early and late–late, or low–high and
high–low, with equal real amplitudes. In the time experiment switches
route the pulses into separate arms and delay the early pulse by the bin
spacing. In the frequency experiment a driven converter couples the two
frequencies. Its conversion phases have opposite signs. We assume the
stated lossless two-mode transformations, perfect overlap on recombination
and no coupling to other modes. No central-peak filter is used.

* `time_path` and `frequency_path` identify all the cells, with opposite
  phase conventions on Bob.
* `time_win` and `frequency_win` include white replacement, symmetric routing
  errors and imperfect threshold counters. A designated output click counts
  even on a double click. All other records, including misses, give false.
-/

namespace PhyslibQuantumOptics.PhotonCHSH.Bins

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open Eberhard Matrix Complex

noncomputable section

/-- In the synchronised arms, apply phase α to the late bin relative
to the delayed early bin and mix on a balanced splitter. -/
def recombine (α : ℝ) : BeamSplitter := cascade balanced (delay α)

/-- Balanced frequency conversion with drive phase α in a convention
where the upper frequency has a minus sign on transmission. -/
def converter (α : ℝ) : BeamSplitter := cascade (delay (-α)) (recombine α)

/-- The two conversion amplitudes carry conjugate phases. -/
theorem converter_matrix (α : ℝ) :
    ((converter α).U : Jones) =
      (Real.sqrt 2 : ℂ)⁻¹ • !![1, ph α; ph (-α), -1] := by
  have h := ph_neg_mul α
  simp [ph] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [converter, recombine, cascade_matrix, balanced, delay,
      Matrix.mul_apply, Fin.sum_univ_two, ph]
  · ring
  · linear_combination (Real.sqrt 2 : ℂ)⁻¹ * h

/-- An early–early plus late–late pair with deterministic routing. -/
def time (A B : Bool → ℝ) : Law :=
  bell .phiPlus (fun x => recombine (A x)) (fun y => recombine (B y))

/-- A low–high plus high–low pair analysed by driven mode conversion. -/
def frequency (A B : Bool → ℝ) : Law :=
  bell .psiPlus (fun x => converter (A x)) (fun y => converter (B y))

private theorem scale :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem fringe_prob (θ : ℝ) :
    normSq ((1 + ph θ) * ((Real.sqrt 2 : ℂ)⁻¹ / 2)) =
      (1 + Real.cos θ) / 4 := by
  rw [map_mul, normSq_one_add_ph, Complex.normSq_div, Complex.normSq_inv,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num [Complex.normSq_apply]
  ring

/-- Interference of the two equal-bin histories gives the sum of phases. -/
theorem time_joint (α β : ℝ) :
    outProb (recombine α).U (recombine β).U (pair .phiPlus) 0 0 =
      (1 + Real.cos (α + β)) / 4 := by
  open scoped Kronecker in
  have ha : ((((recombine α).U : Jones) ⊗ₖ ((recombine β).U : Jones)) *ᵥ
      pair .phiPlus) (0, 0) =
      (1 + ph (α + β)) * ((Real.sqrt 2 : ℂ)⁻¹ / 2) := by
    simp [pair, recombine, cascade_matrix, balanced, delay, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      ph, add_mul, Complex.exp_add]
    linear_combination ((1 + Complex.exp (α * I) * Complex.exp (β * I)) *
      (Real.sqrt 2 : ℂ)⁻¹) * scale
  rw [outProb, ha, fringe_prob]

/-- For opposite bins the output amplitude has an irrelevant common
phase and the coincidence probability depends on the difference. -/
theorem frequency_joint (α β : ℝ) :
    outProb (converter α).U (converter β).U (pair .psiPlus) 0 0 =
      (1 + Real.cos (α - β)) / 4 := by
  open scoped Kronecker in
  have ha : ((((converter α).U : Jones) ⊗ₖ ((converter β).U : Jones)) *ᵥ
      pair .psiPlus) (0, 0) =
      ph β * ((1 + ph (α - β)) * ((Real.sqrt 2 : ℂ)⁻¹ / 2)) := by
    rw [converter_matrix, converter_matrix, ← mul_assoc (ph β), mul_add,
      ← ph_add, show β + (α - β) = α by ring]
    simp [pair, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    linear_combination ((ph β + ph α) * (Real.sqrt 2 : ℂ)⁻¹) * scale
  rw [outProb, ha, map_mul, normSq_ph, one_mul, fringe_prob]

/-- All sixteen cells of the time-bin experiment agree with the path table. -/
theorem time_path (A B : Bool → ℝ) : (time A B).cell = (path A B).cell := by
  funext x y a b
  rw [path_cell]
  exact bell_cell .phiPlus (fun x => recombine (A x)) (fun y => recombine (B y))
    x y a b (time_joint _ _)

/-- Reverse Bob's drive phase for a pair in opposite frequency bins. -/
theorem frequency_path (A B : Bool → ℝ) :
    (frequency A (-B)).cell = (path A B).cell := by
  funext x y a b
  rw [path_cell]
  apply bell_cell .psiPlus (fun x => converter (A x)) (fun y => converter ((-B) y))
  simpa using frequency_joint (A x) (-B y)

/-- Both experiments reach the upper bound on the signed CHSH score. -/
theorem optimum :
    Fine.score (time phaseA phaseB).cell false false = 2 * Real.sqrt 2 ∧
    Fine.score (frequency phaseA (-phaseB)).cell false false = 2 * Real.sqrt 2 ∧
    ∀ A B, |Fine.score (time A B).cell false false| ≤ 2 * Real.sqrt 2 ∧
      |Fine.score (frequency A B).cell false false| ≤ 2 * Real.sqrt 2 := by
  rw [time_path, frequency_path, path_attains]
  refine ⟨rfl, rfl, fun A B => ?_⟩
  rw [time_path, show (frequency A B).cell = (path A (-B)).cell from
    by simpa using frequency_path A (-B)]
  exact ⟨path_bound _ _, path_bound _ _⟩

private theorem same_law {p q : Law} (h : p.cell = q.cell) : p = q := by
  have ha : p.alice = q.alice := by
    funext x
    rw [← p.left x false, ← q.left x false, h]
  have hb : p.bob = q.bob := by
    funext y
    rw [← p.right false y, ← q.right false y, h]
  cases p
  cases q
  congr

/-- The all-trial recorded time-bin law has the same sharp locality
threshold as the path experiment. -/
theorem time_local_iff (s : Setup) :
    (∀ A B, (s.recorded (time A B)).IsLocal) ↔
      |bias s.A * bias s.B| + Real.sqrt 2 * s.contrast ≤ 1 := by
  simp_rw [fun A B => same_law (time_path A B)]
  exact s.path_local_iff

/-- The same criterion holds with independently set converter phases. -/
theorem frequency_local_iff (s : Setup) :
    (∀ A B, (s.recorded (frequency A B)).IsLocal) ↔
      |bias s.A * bias s.B| + Real.sqrt 2 * s.contrast ≤ 1 := by
  rw [← s.path_local_iff]
  constructor
  · intro h A B
    rw [← same_law (frequency_path A B)]
    exact h _ _
  · intro h A B
    simpa [← same_law (frequency_path A (-B))] using h A (-B)

/-- One pair per herald, with the visibility and detector parameters
of `design` and at most 20 and 30 milliradians of differential phase error. -/
theorem time_win (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
    0.81 ≤ (design.recorded (time (phaseA + a) (phaseB + b))).winProb := by
  rw [same_law (time_path _ _)]
  exact path_win a b ha hb

/-- The same detector and phase budgets for frequency conversion.
The sign convention reverses both Bob's target phase and his offset. -/
theorem frequency_win (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
    0.81 ≤ (design.recorded (frequency (phaseA + a) (-(phaseB + b)))).winProb := by
  rw [same_law (frequency_path _ _)]
  exact path_win a b ha hb

end
end PhyslibQuantumOptics.PhotonCHSH.Bins
