/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.JonesPlate
import PhyslibQuantumOptics.Sources.OpticalTable

/-!
# Polarisation Bell pairs and the four joint output probabilities

The input basis is H,V. A half-wave plate at half the stated angle
precedes each fixed polarising splitter. Angles are in radians. Each
station calls its H output true and its V output false.

* `prepare_pair` obtains each state from the balanced Eberhard input
  by operations on Bob’s photon alone.
* `bell_cell` reduces all four cells of any lossless analysis of a
  Bell state to one coincidence probability.
* `linear_cell` gives the complete table for each of Φ⁺, Φ⁻, Ψ⁺ and Ψ⁻.
* `singlet_cell` gives the singlet table with correlation −cos 2(α − β).
* `linear_optimal` exhibits settings attaining 2√2 in absolute value
  and bounds the score at all other linear settings.

Each arm carries exactly one photon and both outputs are distinguished.
Readout errors can be applied afterwards to the full table.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell Eberhard Matrix Complex
open Real (pi)

noncomputable section

/-- In order, (HH ± VV)/√2 and (HV ± VH)/√2. -/
inductive Kind
  | phiPlus | phiMinus | psiPlus | psiMinus
  deriving DecidableEq

/-- Amplitudes in the lab basis. -/
def pair (k : Kind) : PairState := fun ij =>
  let w := (Real.sqrt 2 : ℂ)⁻¹
  match k with
  | .phiPlus => if ij.1 = ij.2 then w else 0
  | .phiMinus => if ij.1 = ij.2 then (if ij.1 = 0 then w else -w) else 0
  | .psiPlus => if ij.1 = ij.2 then 0 else w
  | .psiMinus => if ij.1 = ij.2 then 0 else (if ij.1 = 0 then w else -w)

/-- Local preparation on Bob's photon. The half-wave plate at zero
reverses the phase of V. The one at π/4 exchanges H and V. -/
def prepare : Kind → BeamSplitter
  | .phiPlus => axes 0
  | .phiMinus => pbs 0
  | .psiPlus => pbs (pi / 2)
  | .psiMinus => cascade (pbs (pi / 2)) (pbs 0)

/-- Beginning with the normalised Eberhard state at ratio one, the local
plates prepare each of the four Bell states. The entangled input itself
is assumed. -/
theorem prepare_pair (k : Kind) (i j : Fin 2) :
    (((prepare k).U : Jones) *ᵥ fun t => Eberhard.state 1 (i, t)) j = pair k (i, j) := by
  cases k <;> simp only [prepare, cascade_matrix, pbs_matrix] <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pair, axes, Eberhard.state, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply]

private theorem weight : normSq (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Each Bell input has total squared norm one. -/
theorem pair_total (k : Kind) : ∑ ij, normSq (pair k ij) = 1 := by
  cases k <;> norm_num [pair, Fintype.sum_prod_type, Fin.sum_univ_two, weight]

/-- Arbitrary lossless analysers on the two arms of the pair. -/
def bell (k : Kind) (U V : Bool → BeamSplitter) : Law :=
  photons (pair k) (pair_total k) U V

/-- Every local analyser gives a fair bit, including complex analysers. -/
theorem marginals (k : Kind) (U V : Bool → BeamSplitter) (x y : Bool) :
    (bell k U V).alice x = 1 / 2 ∧ (bell k U V).bob y = 1 / 2 := by
  have hu := (U x).normSq_row0
  have hv := (V y).normSq_row0
  unfold BeamSplitter.e at hu hv
  cases k <;> simp [bell, photons, first, second, mulVec, dotProduct, pair,
    Fin.sum_univ_two] <;> constructor <;> linarith

/-- A coincidence and two uniform marginals determine the entire table. -/
theorem bell_cell (k : Kind) (U V : Bool → BeamSplitter) (x y a b : Bool)
    {E : ℝ} (h : outProb (U x).U (V y).U (pair k) 0 0 = (1 + E) / 4) :
    (bell k U V).cell x y a b = (1 + (if a = b then (1 : ℝ) else -1) * E) / 4 := by
  let p := bell k U V
  have h' : p.cell x y true true = (1 + E) / 4 := h
  have ha := (p.left x y).trans (marginals k U V x y).1
  have hb := (p.right x y).trans (marginals k U V x y).2
  have ht := p.total x y
  simp only [Fintype.sum_bool] at ha hb ht
  change p.cell x y a b = _
  cases a <;> cases b <;> norm_num <;> linarith

/-- Linear polarisation analysis at the two chosen angles. -/
def linear (k : Kind) (A B : Bool → ℝ) : Law :=
  bell k (fun x => pbs (A x)) (fun y => pbs (B y))

/-- A sum of angles for Φ⁻ and Ψ⁺, a difference for Φ⁺ and Ψ⁻. -/
def angle (k : Kind) (α β : ℝ) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => α - β
  | .phiMinus | .psiPlus => α + β

/-- The sign distinguishes parallel and crossed pairs in the lab basis. -/
def fringe (k : Kind) (α β : ℝ) : ℝ :=
  let c := Real.cos (2 * angle k α β)
  match k with
  | .phiPlus | .phiMinus => c
  | .psiPlus | .psiMinus => -c

private def projection (k : Kind) (α β : ℝ) : ℝ :=
  match k with
  | .phiPlus => Real.cos (α - β)
  | .phiMinus => Real.cos (α + β)
  | .psiPlus => Real.sin (α + β)
  | .psiMinus => -Real.sin (α - β)

/-- Probability of both photons in the positive ports, from the tensor
product of the two Jones matrices. -/
theorem linear_joint (k : Kind) (α β : ℝ) :
    outProb (pbs α).U (pbs β).U (pair k) 0 0 = (1 + fringe k α β) / 4 := by
  open scoped Kronecker in
  have ha : ((((pbs α).U : Jones) ⊗ₖ ((pbs β).U : Jones)) *ᵥ pair k) (0, 0) =
      (projection k α β : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pbs_matrix, pbs_matrix]
    cases k <;> simp [pair, projection, mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Real.cos_sub, Real.cos_add, Real.sin_sub,
      Real.sin_add] <;> ring
  unfold outProb
  rw [ha, map_mul, weight, Complex.normSq_ofReal]
  cases k <;> simp only [projection, fringe, angle, Real.cos_two_mul] <;>
    nlinarith [Real.sin_sq_add_cos_sq (α + β), Real.sin_sq_add_cos_sq (α - β)]

/-- The four probabilities for any of the Bell inputs and any linear analyser settings. -/
theorem linear_cell (k : Kind) (A B : Bool → ℝ) (x y a b : Bool) :
    (linear k A B).cell x y a b =
      (1 + (if a = b then (1 : ℝ) else -1) * fringe k (A x) (B y)) / 4 :=
  bell_cell k (fun x => pbs (A x)) (fun y => pbs (B y)) x y a b (linear_joint k _ _)

/-- Full singlet law including outcomes at orthogonal analyser ports. -/
theorem singlet_cell (A B : Bool → ℝ) (x y a b : Bool) :
    (linear .psiMinus A B).cell x y a b =
      (1 + (if a = b then (1 : ℝ) else -1) * (-Real.cos (2 * (A x - B y)))) / 4 :=
  linear_cell .psiMinus A B x y a b

/-- The signed parity mean equals the stated polarisation fringe. -/
theorem linear_corr (k : Kind) (A B : Bool → ℝ) (x y : Bool) :
    Fine.corr (linear k A B).cell x y = fringe k (A x) (B y) := by
  simp [Fine.corr, linear_cell]
  ring

/-- The signed CHSH combination for a cosine of the sum of phases. -/
def phaseScore (A B : Bool → ℝ) : ℝ :=
  bellS (fun a b => Real.cos (a + b)) (A false) (A true) (B false) (B true)

/-- No four settings of the cosine fringe exceed 2√2 in absolute value. -/
theorem phase_bound (A B : Bool → ℝ) : |phaseScore A B| ≤ 2 * Real.sqrt 2 := by
  rw [← abs_neg]
  convert Bell.abs_bellS_cos_le 0 (A false) (A true) (B false) (B true) using 2
  simp only [phaseScore, bellS, sub_zero]
  ring

/-- Alice's quadrature pair. -/
def phaseA (x : Bool) : ℝ := if x then pi / 2 else 0

/-- Bob's settings for a fringe in the sum of phases. -/
def phaseB (y : Bool) : ℝ := if y then pi / 4 else -pi / 4

/-- The phase choices used for the balanced interferometers achieve equality. -/
theorem optimal_phase : phaseScore phaseA phaseB = 2 * Real.sqrt 2 := by
  simp only [phaseScore, bellS, phaseA, phaseB, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [show pi / 2 + -pi / 4 = pi / 4 by ring,
    show pi / 2 + pi / 4 = pi - pi / 4 by ring, Real.cos_pi_sub,
    neg_div, Real.cos_neg, Real.cos_pi_div_four]
  ring

/-- Sign of the correlation at zero angle. -/
def parity : Kind → ℝ
  | .phiPlus | .phiMinus => 1
  | .psiPlus | .psiMinus => -1

/-- Bob's effective phase includes the orientation of the source. -/
def bobPhase (k : Kind) (β : ℝ) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => -(2 * β)
  | .phiMinus | .psiPlus => 2 * β

/-- The physical angle doubles in the phase of each correlation. -/
theorem fringe_phase (k : Kind) (α β : ℝ) :
    fringe k α β = parity k * Real.cos (2 * α + bobPhase k β) := by
  cases k <;> simp [fringe, angle, parity, bobPhase, mul_add, sub_eq_add_neg]

/-- A phase and sign change reduces each polarisation score to the same cosine problem. -/
theorem linear_score (k : Kind) (A B : Bool → ℝ) :
    Fine.score (linear k A B).cell false false =
      parity k * phaseScore (fun x => 2 * A x) (fun y => bobPhase k (B y)) := by
  simp only [Fine.score, linear_corr, fringe_phase, phaseScore, bellS, Bool.not_false]
  ring

/-- Alice's physical angles 0, π/4. -/
def aliceAngle (x : Bool) : ℝ := phaseA x / 2

/-- Bob uses π/8 and −π/8 in the order fixed by the source. -/
def bobAngle (k : Kind) (y : Bool) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => -(phaseB y / 2)
  | .phiMinus | .psiPlus => phaseB y / 2

/-- Attainment with a signed score. In particular, Ψ⁻ gives −2√2. -/
theorem linear_attains (k : Kind) :
    Fine.score (linear k aliceAngle (bobAngle k)).cell false false =
      parity k * (2 * Real.sqrt 2) := by
  have ha : (fun x => 2 * aliceAngle x) = phaseA := by funext x; unfold aliceAngle; ring
  have hb : (fun y => bobPhase k (bobAngle k y)) = phaseB := by
    funext y
    cases k <;> simp only [bobPhase, bobAngle] <;> ring
  rw [linear_score, ha, hb, optimal_phase]

/-- No other linear settings give a larger absolute CHSH score. -/
theorem linear_optimal (k : Kind) (A B : Bool → ℝ) :
    |Fine.score (linear k A B).cell false false| ≤
      |Fine.score (linear k aliceAngle (bobAngle k)).cell false false| := by
  rw [linear_attains, linear_score, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * Real.sqrt 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (phase_bound _ _) (abs_nonneg _)

end
end PhyslibQuantumOptics.PhotonCHSH
