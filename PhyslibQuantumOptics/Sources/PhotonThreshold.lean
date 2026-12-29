/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PhotonNoise

/-!
# Exact local threshold with visibility, finite extinction and loss

For a fixed readout, let C be the contrast after all channels and d the
product of the two counter biases. Every choice of four path phases
gives a local table exactly when |d| + √2 C ≤ 1. The same criterion holds
for every choice of four linear polarisation analysers on Φ⁺.

* `path_local_iff` checks all eight facets at all path phases.
* `polarisation_local_iff` transports the criterion through the equivalence
  of the complete tables.
* `clean_iff` isolates visibility and routing errors for perfect counters.

The local hidden-state model may depend on which four settings make
up the experiment. The result makes no assertion of a single local
model on the continuum of all angles.
-/

namespace PhyslibQuantumOptics.PhotonCHSH.Setup

open PhyslibQuantumMechanics Eberhard Real

noncomputable section

variable (s : Setup)

private theorem phase_extremes :
    (∀ A B, |s.score (phaseScore A B)| ≤ 2) ↔
      |bias s.A * bias s.B| + √2 * s.contrast ≤ 1 := by
  constructor
  · intro h
    have h₁ := h phaseA phaseB
    have h₂ := h (fun x => phaseA x + π) phaseB
    have hn : phaseScore (fun x => phaseA x + π) phaseB = -phaseScore phaseA phaseB := by
      simp only [phaseScore, Bell.bellS, add_right_comm (phaseA _) π, cos_add_pi]
      ring
    rw [hn, optimal_phase, score, abs_le] at h₂
    rw [optimal_phase, score, abs_le] at h₁
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  · intro h A B
    unfold score
    refine le_trans (abs_add_le _ _) ?_
    rw [mul_assoc, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul s.contrast, abs_of_nonneg s.contrast_nonneg]
    linarith [mul_le_mul_of_nonneg_left (phase_bound A B) s.contrast_nonneg]

/-- Exact boundary for locality of every four-setting path test. -/
theorem path_local_iff :
    (∀ A B, (s.recorded (path A B)).IsLocal) ↔
      |bias s.A * bias s.B| + √2 * s.contrast ≤ 1 := by
  rw [← s.phase_extremes]
  constructor
  · intro h A B
    have h₀ := (Law.local_iff_facets _).mp (h A B) false false
    rwa [s.recorded_score (path_fair _ _), path_score] at h₀
  · intro h A B
    apply (Law.local_iff_facets _).mpr
    intro x y
    rw [s.recorded_score (path_fair _ _)]
    let A' := fun u : Bool => if u then A (!x) else A x
    let B' := fun v : Bool => if v then B (!y) else B y
    simpa only [Fine.score, path_corr, phaseScore, Bell.bellS, A', B',
      Bool.false_eq_true, ↓reduceIte] using h A' B'

private theorem recorded_linear (A B : Bool → ℝ) :
    (s.recorded (path A B)).IsLocal ↔
      (s.recorded (linear .phiPlus (fun x => A x / 2) (fun y => -B y / 2))).IsLocal := by
  rw [Law.local_iff_facets, Law.local_iff_facets]
  simp only [Fine.Facets, s.recorded_score (path_fair _ _),
    s.recorded_score (linear_fair _ _ _), path_linear]

/-- Exact boundary for locality of every four-setting linear test on Φ⁺. -/
theorem polarisation_local_iff :
    (∀ A B, (s.recorded (linear .phiPlus A B)).IsLocal) ↔
      |bias s.A * bias s.B| + √2 * s.contrast ≤ 1 := by
  rw [← s.path_local_iff]
  constructor
  · exact fun h A B => (s.recorded_linear A B).mpr (h _ _)
  · intro h A B
    have h₀ := (s.recorded_linear (fun x => 2 * A x) (fun y => -(2 * B y))).mp (h _ _)
    simpa only [neg_neg, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h₀

/-- With perfect detection the visibility required for violation scales
inversely with the two independent routing contrasts. -/
theorem clean_iff (ha : s.A.eff = 1) (hb : s.B.eff = 1)
    (h₁ : s.A.bg = 0) (h₂ : s.B.bg = 0) :
    (∃ A B, ¬(s.recorded (linear .phiPlus A B)).IsLocal) ↔
      1 / √2 < s.v * (1 - 2 * s.e) * (1 - 2 * s.f) := by
  have h := not_congr s.polarisation_local_iff
  simp only [not_forall] at h
  rw [h, not_le, div_lt_iff₀ (by positivity)]
  simp [bias, contrast, Counter.gain, ha, hb, h₁, h₂, mul_comm]

end
end PhyslibQuantumOptics.PhotonCHSH.Setup
