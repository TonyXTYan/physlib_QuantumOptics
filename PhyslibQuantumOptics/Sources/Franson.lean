/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PhotonNoise

/-!
# Franson interference with a passive splitter at each entrance

Two balanced interferometers have the same nonzero imbalance. The source
is coherent over the common delay. Short–short and long–long histories
overlap coherently with no distinguishing absolute emission time, while
the two crossed histories are resolved by their opposite relative delays.
These are assumptions of the three-peak model. There is one pair per trial.

* `central` and `sides` calculate the probabilities from path amplitudes.
* `conditional` recovers the path fringe on the central half of the data.
* `all_peaks` and `unfiltered_local` show that retaining all output bits
  gives a local table for any four phases. The peak cut uses both times
  and is unavailable to either station acting alone.
-/

namespace PhyslibQuantumOptics.PhotonCHSH.Franson

open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open Eberhard Complex

noncomputable section

/-- Relative delay with Alice's time minus Bob's as the sign convention. -/
inductive Peak
  | early | central | late
  deriving DecidableEq

/-- Product of the two balanced splitter amplitudes along one arm.
The long arm acquires the analyser phase. Port zero is true. -/
def arm (α : ℝ) (a long : Bool) : ℂ :=
  if long then (if a then ph α else -ph α) / 2 else 1 / 2

/-- The passive distribution of both ports and their relative delay.
Only equal-delay alternatives are summed before taking the squared norm. -/
def peak (A B : Bool → ℝ) (x y a b : Bool) : Peak → ℝ
  | .early => normSq (arm (A x) a false * arm (B y) b true)
  | .central => normSq (arm (A x) a false * arm (B y) b false +
                       arm (A x) a true * arm (B y) b true)
  | .late => normSq (arm (A x) a true * arm (B y) b false)

variable (A B : Bool → ℝ)

private theorem arm_weight (α : ℝ) (a long : Bool) : normSq (arm α a long) = 1 / 4 := by
  cases a <;> cases long <;> norm_num [arm, Complex.normSq_div, normSq_ph, Complex.normSq_ofNat]

/-- Both side peaks have independent uniform outputs with weight 1/4 per peak. -/
theorem sides (x y a b : Bool) :
    peak A B x y a b .early = 1 / 16 ∧ peak A B x y a b .late = 1 / 16 := by
  norm_num [peak, map_mul, arm_weight]

/-- The interfering histories give half of each path probability. -/
theorem central (x y a b : Bool) :
    peak A B x y a b .central = (path A B).cell x y a b / 2 := by
  have ham : arm (A x) a false * arm (B y) b false +
             arm (A x) a true * arm (B y) b true =
      (if a = b then 1 + ph (A x + B y) else 1 - ph (A x + B y)) / 4 := by
    cases a <;> cases b <;> simp [arm, ph_add] <;> ring
  rw [peak, ham, path_cell, Complex.normSq_div]
  split <;> norm_num [normSq_one_add_ph, normSq_one_sub_ph, Complex.normSq_ofNat] <;> ring

/-- The probability of falling into the central peak is 1/2 at every setting pair. -/
theorem fraction (x y : Bool) :
    ∑ a, ∑ b, peak A B x y a b .central = 1 / 2 := by
  simp only [central, ← Finset.sum_div, Law.total]

/-- Conditional probability given that the two time tags coincide. -/
def selected : Fine.Table := fun x y a b =>
  peak A B x y a b .central / (∑ i, ∑ j, peak A B x y i j .central)

/-- The exact conditional fringe has unit visibility. -/
theorem conditional : selected A B = (path A B).cell := by
  funext x y a b
  rw [selected, fraction, central]
  ring

/-- The output table when no trial is discarded. -/
def unfiltered : Law := white (path A B) (1/2) (by norm_num)

/-- Adding observed counts over the three peaks gives the output law. -/
theorem all_peaks (x y a b : Bool) :
    peak A B x y a b .early + peak A B x y a b .central + peak A B x y a b .late =
      (unfiltered A B).cell x y a b := by
  rw [(sides A B x y a b).1, (sides A B x y a b).2, central]
  simp only [unfiltered, white]
  ring

/-- Every joint distribution of ports and relative delays is normalised. -/
theorem total (x y : Bool) :
    ∑ a, ∑ b, (peak A B x y a b .early + peak A B x y a b .central +
      peak A B x y a b .late) = 1 := by
  simp only [all_peaks, Law.total]

/-- Without the timing cut every signed facet is halved. -/
theorem dilution (x y : Bool) :
    Fine.score (unfiltered A B).cell x y = Fine.score (selected A B) x y / 2 := by
  rw [conditional, unfiltered, white_score]
  ring

/-- At the optimal phases the central score is 2√2 and the raw score is √2. -/
theorem contrast :
    Fine.score (selected phaseA phaseB) false false = 2 * Real.sqrt 2 ∧
    Fine.score (unfiltered phaseA phaseB).cell false false = Real.sqrt 2 := by
  rw [dilution, conditional, path_attains]
  exact ⟨rfl, by ring⟩

private theorem diluted_local (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (white (unfiltered A B) v hv).IsLocal := by
  apply (Law.local_iff_facets _).mpr
  intro x y
  rw [white_score, dilution, conditional, abs_mul, abs_of_nonneg hv.1, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_of_le_one_left (by positivity) hv.2) ?_
  let A' := fun u : Bool => if u then A (!x) else A x
  let B' := fun v : Bool => if v then B (!y) else B y
  have h : |Fine.score (path A B).cell x y| ≤ 2 * Real.sqrt 2 := by
    simpa only [Fine.score, path_corr, phaseScore, Bell.bellS, A', B',
      Bool.false_eq_true, ↓reduceIte] using phase_bound A' B'
  have ht : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Keeping all three peaks admits a local model for every choice of phases. -/
theorem unfiltered_local : (unfiltered A B).IsLocal := by
  rw [Law.local_iff_facets]
  have h := (Law.local_iff_facets _).mp (diluted_local A B 1 (by norm_num))
  intro x y
  simpa only [white_score, one_mul] using h x y

/-- White replacement, routing errors and local counters cannot turn
the all-trial port table into a violation. -/
theorem recorded_local (s : Setup) : (s.recorded (unfiltered A B)).IsLocal := by
  apply Law.read_local
  apply Law.read_local
  exact diluted_local A B s.v s.hv

end
end PhyslibQuantumOptics.PhotonCHSH.Franson
