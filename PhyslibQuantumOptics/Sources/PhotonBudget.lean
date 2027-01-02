/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.AnalyserTolerance
import PhyslibQuantumOptics.Sources.PhotonNoise
import PhyslibQuantumOptics.Sources.OpticalEvidence

/-!
# From four misaligned analysers to monitored Bell evidence

* `Setup.path_iff` and `Setup.linear_iff` give necessary and sufficient
  conditions for a positive Clauser–Horne score at **every** allowed
  combination of the four errors.
* `linear_win` and `path_win` certify a uniform-setting win probability
  of at least 81% with imperfect visibility, routing errors, unequal
  losses and background, for all settings inside the design tolerances.
* `false_alarm` bounds the chance of ever reaching 20 with stake 1/6 at
  5% under the conditional local null with memory and uniform settings.
* `miss` gives at most 5% misses by 1,137 trials for independent repetitions
  of any fixed optical law with at least that win probability.

The numerical design is an example. Each herald supplies one pair.
No calibration, causal separation or setting independence is inferred
from the measured score.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open PhyslibQuantumMechanics Eberhard Real

noncomputable section

namespace Setup

variable (s : Setup)

/-- Worst recorded CHSH score for total effective phase budget θ. -/
def floorScore (θ : ℝ) : ℝ := s.score (2 * √2 * cos θ)

/-- Worst-case lower bound on the recorded path score with bounded phase errors. -/
theorem path_floor {ε δ : ℝ} (he : ε ≤ π / 4) (hd : δ ≤ π / 4)
    (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ ε) (hb : ∀ y, |b y| ≤ δ) :
    s.floorScore (ε + δ) ≤
      Fine.score (s.recorded (path (phaseA + a) (phaseB + b))).cell false false := by
  rw [recorded_score s (path_fair _ _), path_score]
  exact s.monotone (phase_floor he hd a b ha hb)

/-- Exact criterion for a positive recorded Clauser–Horne score throughout the phase budgets. -/
theorem path_iff {ε δ : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) (π / 4))
    (hd : δ ∈ Set.Icc (0 : ℝ) (π / 4)) :
    (∀ a b : Bool → ℝ, (∀ x, |a x| ≤ ε) → (∀ y, |b y| ≤ δ) →
      0 < (s.recorded (path (phaseA + a) (phaseB + b))).ch) ↔ 2 < s.floorScore (ε + δ) := by
  simp_rw [s.readout_iff (path_fair _ _), path_score]
  constructor
  · intro h
    have h₀ := h (fun _ => ε) (fun _ => δ) (fun _ => (abs_of_nonneg he.1).le)
      (fun _ => (abs_of_nonneg hd.1).le)
    rw [phase_offset] at h₀
    exact h₀
  · intro h a b ha hb
    exact lt_of_lt_of_le h (s.monotone (phase_floor he.2 hd.2 a b ha hb))

/-- Worst-case lower bound on the recorded Φ⁺ score with bounded angle errors. -/
theorem polarisation_floor {ε δ : ℝ} (he : ε ≤ π / 8) (hd : δ ≤ π / 8)
    (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ ε) (hb : ∀ y, |b y| ≤ δ) :
    s.floorScore (2 * (ε + δ)) ≤ Fine.score
      (s.recorded (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b))).cell
        false false := by
  rw [recorded_score s (linear_fair _ _ _)]
  exact s.monotone (linear_floor he hd a b ha hb)

/-- Exact criterion for a positive recorded Clauser–Horne score throughout the angle budgets. -/
theorem linear_iff {ε δ : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) (π / 8))
    (hd : δ ∈ Set.Icc (0 : ℝ) (π / 8)) :
    (∀ a b : Bool → ℝ, (∀ x, |a x| ≤ ε) → (∀ y, |b y| ≤ δ) →
      0 < (s.recorded (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b))).ch)
    ↔ 2 < s.floorScore (2 * (ε + δ)) := by
  simp_rw [s.readout_iff (linear_fair _ _ _), linear_shifted]
  constructor
  · intro h
    have h₀ := h (fun _ => ε) (fun _ => -δ) (fun _ => (abs_of_nonneg he.1).le)
      (fun _ => by rw [abs_neg, abs_of_nonneg hd.1])
    rw [phase_offset, show 2 * ε + -(2 * -δ) = 2 * (ε + δ) by ring] at h₀
    exact h₀
  · intro h a b ha hb
    have hbound := linear_floor he.2 hd.2 a b ha hb
    rw [linear_shifted] at hbound
    exact lt_of_lt_of_le h (s.monotone hbound)

end Setup

/-- The example retains 98% of the input, with wrong-port probabilities
0.5% and 0.8%, efficiencies 97% and 95%, and background probabilities
0.01% and 0.02%. -/
def design : Setup :=
  ⟨0.98, 0.005, 0.008, by norm_num, by norm_num, by norm_num,
    ⟨0.97, 0.0001, by norm_num, by norm_num⟩,
    ⟨0.95, 0.0002, by norm_num, by norm_num⟩⟩

/-- Lower bound on the reported score including misses. -/
theorem design_floor : 2.48 ≤ design.floorScore 0.05 := by
  have hs : 1.414 ≤ √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hc : 0.99875 ≤ cos 0.05 := by
    rw [show (0.05 : ℝ) = 2 * 0.025 by norm_num, Real.cos_two_mul']
    linarith [sin_sq_le_sq (x := 0.025), sin_sq_add_cos_sq 0.025]
  have hb : 2.824 ≤ 2 * √2 * cos 0.05 := by
    linarith [mul_le_mul hs hc (by norm_num) (Real.sqrt_nonneg 2)]
  refine le_trans ?_ (design.monotone hb)
  norm_num [Setup.score, Setup.contrast, design, bias, Counter.gain]

private theorem design_win {p : Law}
    (h : design.floorScore 0.05 ≤ Fine.score p.cell false false) : 0.81 ≤ p.winProb := by
  rw [Law.score_eq] at h
  rw [Law.winProb_eq]
  linarith [design_floor]

/-- Path experiment with phase budgets of 20 and 30 milliradians. -/
theorem path_win (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
    0.81 ≤ (design.recorded (path (phaseA + a) (phaseB + b))).winProb := by
  apply design_win
  rw [show (0.05 : ℝ) = 0.02 + 0.03 by norm_num]
  exact design.path_floor (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi]) a b ha hb

/-- Polarisation experiment with analyser budgets of 10 and 15 milliradians. -/
theorem linear_win (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.01) (hb : ∀ y, |b y| ≤ 0.015) :
    0.81 ≤ (design.recorded (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b))).winProb := by
  apply design_win
  rw [show (0.05 : ℝ) = 2 * (0.01 + 0.015) by norm_num]
  exact design.polarisation_floor (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
    a b ha hb

open MeasureTheory PhyslibQuantumMechanics.CHSH

/-- False alarm probability for the prespecified stake with arbitrary
memory under the conditional local null. -/
theorem false_alarm {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Run F) (h : R.Local μ (1 / 4)) :
    μ.real {ω | ∃ n, 20 ≤ R.evidence
      (constantStake F (1 / 6) (by norm_num)) (advantage (1 / 4)) n ω} ≤ 1 / 20 :=
  R.anytime _ (by norm_num) h (by norm_num)

set_option exponentiation.threshold 1200 in
/-- Exact rational bound on the threshold times the 1,137-step reciprocal moment. -/
theorem budget : 20 * ((4352 : ℝ) / 4375) ^ 1137 ≤ 1 / 20 := by norm_num

/-- Uniform settings and independent repetitions of the same recorded law.
The floor of 81% on game wins suffices for the stated count. -/
theorem miss (p : Law) (hp : 0.81 ≤ p.winProb) :
    (Measure.infinitePi (fun _ : ℕ => p.records)).real
      {ω | ∀ i ≤ 1137, (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) (1 / 6) (by norm_num)) (advantage (1 / 4)) i ω < 20}
      ≤ 1 / 20 := by
  refine le_trans (stream_power p.records measurable_id
    (advantage_abs (ℓ := 1 / 4) (by norm_num)) (b := 1 / 6) (by norm_num)
    (c := 20) (by norm_num) (r := 4352 / 4375) (by norm_num) ?_ 1137) budget
  simp only [id_eq, Law.reciprocal_eq]
  norm_num
  linarith

end
end PhyslibQuantumOptics.PhotonCHSH
