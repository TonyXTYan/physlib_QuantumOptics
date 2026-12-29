/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.RemoteSignal

/-!
# Conditioning on a central herald before the settings

Each optical arm is a polarisation-independent erasure channel.
Given both photons survive, the detector recognises both
opposite-polarisation coincidences at distinct ports and no other
pattern. If at least one photon is lost, a false flag can fire instead.
Such a flag is assumed to leave a maximally mixed atomic pair. The
model allows unequal efficiencies but no further source errors.

* `success` includes the genuine and accidental flags. Every flag is kept.
* `visible_eq` expresses dilution of the shared coherence by false flags.
* `herald_total` and `condition` derive the denominator and every
  conditional atomic cell from the joint experiment.
* `fidelity_eq` does the same for a Φ⁺ fidelity measurement.
-/

namespace PhyslibQuantumOptics.Remote

open PhyslibQuantumMechanics AtomicBell Circuit Real

noncomputable section

/-- Per-photon survival, accidental probability given erasure, and squared
wave-packet overlap. The positivity condition excludes a zero denominator. -/
structure Setup where
  left : Set.Icc (0:ℝ) 1
  right : Set.Icc (0:ℝ) 1
  accidental : Set.Icc (0:ℝ) 1
  mode : Set.Icc (0:ℝ) 1
  live : 0 < left.val * right.val / 4 + (1 - left.val * right.val) * accidental.val

namespace Setup

variable (S : Setup)

/-- Survival of both photons under independent transport. -/
def survive : ℝ := S.left.val * S.right.val

/-- Probability that one of the two genuine herald patterns occurs. -/
def signal : ℝ := S.survive / 4

/-- Probability of an accidental herald per source attempt. -/
def background : ℝ := (1 - S.survive) * S.accidental.val

/-- Probability of the central flag, before either endpoint chooses. -/
def success : ℝ := S.signal + S.background

/-- Population fraction of flagged trials from a true coincidence. -/
def trueFraction : ℝ := S.signal / S.success

/-- Signed transverse correlation at equal zero azimuths. -/
def visibility : ℝ := S.trueFraction * S.mode.val

/-- Probability that a Φ⁺ projection succeeds on the heralded pair. -/
def fidelity : ℝ := S.trueFraction * ((1 + S.mode.val)/2) + (1 - S.trueFraction) / 4

theorem survive_mem : S.survive ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg S.left.property.1 S.right.property.1,
    (mul_le_of_le_one_right S.left.property.1 S.right.property.2).trans S.left.property.2⟩

theorem dark_nonneg : 0 ≤ S.background :=
  mul_nonneg (sub_nonneg.mpr S.survive_mem.2) S.accidental.property.1

theorem success_mem : S.success ∈ Set.Ioc (0:ℝ) 1 := by
  have h := mul_le_of_le_one_right (sub_nonneg.mpr S.survive_mem.2) S.accidental.property.2
  rw [success, signal, background]
  exact ⟨S.live, by linarith [S.survive_mem.1]⟩

theorem trueFraction_mem : S.trueFraction ∈ Set.Icc (0:ℝ) 1 := by
  rw [trueFraction]
  exact ⟨div_nonneg (div_nonneg S.survive_mem.1 (by norm_num)) S.success_mem.1.le,
    (div_le_one S.success_mem.1).mpr (le_add_of_nonneg_right S.dark_nonneg)⟩

theorem visibility_mem : S.visibility ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg S.trueFraction_mem.1 S.mode.property.1,
    (mul_le_of_le_one_right S.trueFraction_mem.1 S.mode.property.2).trans S.trueFraction_mem.2⟩

/-- The visibility equals the mode factor without false heralds,
regardless of how unequal the efficiencies are. -/
theorem visible_eq (h : S.accidental.val = 0) :
    S.visibility = S.mode.val ∧ S.success = S.survive / 4 := by
  have h₀ : S.signal = S.success := by simp [success, background, h]
  rw [visibility, trueFraction, h₀, div_self S.success_mem.1.ne', one_mul]
  exact ⟨rfl, h₀.symm⟩

theorem fidelity_visibility :
    S.fidelity = (1 + S.trueFraction + 2*S.visibility) / 4 := by
  rw [fidelity, visibility]
  ring

/-- Joint rate of the central flag and a rank-one spin projection,
with genuine rate w conditional on both photons reaching the station. -/
def flagged (w : ℝ) : ℝ := S.survive * w + S.background / 4

private theorem mix (w : ℝ) :
    S.flagged w / S.success = S.trueFraction * (4*w) + (1 - S.trueFraction)/4 := by
  rw [flagged, trueFraction]
  have hp := S.success_mem.1
  field_simp
  unfold success signal
  ring

variable {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℂ ι)

/-- Summing all spin projections gives the pre-choice flag probability. -/
theorem herald_total (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (θ p η q : ℝ) :
    (∑ a, ∑ b, S.flagged (spin f g (analyser θ p) (analyser η q) a b)) = S.success := by
  simp only [flagged, Finset.sum_add_distrib, ← Finset.mul_sum, quarter f g hf hg,
    Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
    success, signal]
  ring

/-- Conditional Φ⁺ probability including all accidental flags. -/
theorem fidelity_eq (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hm : overlapSq f g = S.mode.val) :
    let s := (↑(√2 / 2 : ℝ) : ℂ)
    S.flagged (weight f g s s) / S.success = S.fidelity := by
  intro s
  rw [mix, show weight f g s s = _ from bell_weight f g hf hg, hm, fidelity]
  ring

/-- Use equatorial rotations on every flagged trial. The mode mismatch
and loss terms combine into the observed visibility. -/
theorem condition (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hm : overlapSq f g = S.mode.val)
    (p q : ℝ) (a b : Bool) :
    S.flagged (spin f g (analyser (π/2) p) (analyser (π/2) q) a b) / S.success =
      fair (S.visibility * cos (p + q)) (index a) (index b) := by
  rw [mix]
  have he := equator f g hf hg p q a b
  rw [hm, div_eq_mul_inv, show ((1/4:ℝ)⁻¹) = 4 by norm_num, mul_comm _ (4:ℝ)] at he
  rw [he, fair, fair, visibility]
  ring

end Setup
end
end PhyslibQuantumOptics.Remote
