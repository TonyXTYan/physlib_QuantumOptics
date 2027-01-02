/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PathBell

/-!
# Sharp calibration tolerances for optimal Bell analysers

Each setting may have a different error. Suppose both phase errors on
Alice's side have magnitude at most ε and both on Bob's side at most δ,
with each bound at most π/4. Then the smallest possible signed CHSH
score for the path experiment is 2√2 cos(ε + δ). It occurs when the four
errors use the full budgets with the same sign.

* `phase_floor` permits unrelated errors at the four settings.
* `phase_offset` checks attainability and cancellation of opposite offsets.
* `path_robust_iff` gives the exact condition for a guaranteed violation.
* `linear_robust_iff` halves the angular tolerance for Φ⁺ polarisation
  analysers. The dangerous offsets there have opposite signs.

The errors concern the measurement axes or the interferometer phases.
Half-wave plate axis errors are doubled again in the analyser angles.
The input and detectors are ideal here.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open PhyslibQuantumMechanics Real

noncomputable section

private theorem angle_control {x ε : ℝ} (hx : |x| ≤ ε) (he : ε ≤ π / 4) :
    cos ε ≤ cos x ∧ |sin x| ≤ sin ε ∧ sin ε ≤ cos ε := by
  have hn := (abs_nonneg _).trans hx
  have hp : ε ≤ π := by linarith [pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hp hx
    rwa [cos_abs] at h
  · rw [abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans hp)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, abs_nonneg x])
      (by linarith [pi_pos]) hx
  · have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ ε)
      (by linarith [pi_pos]) he
    have h₂ := cos_le_cos_of_nonneg_of_le_pi hn (by linarith [pi_pos]) he
    rw [sin_pi_div_four] at h₁
    rw [cos_pi_div_four] at h₂
    exact h₁.trans h₂

/-- One of the four interference terms with its sign convention. -/
private def term (s x y : ℝ) : ℝ := cos (x + y) + s * sin (x + y)

-- The two sine terms on the left cancel between the four settings.
private theorem term_floor {ε δ x y : ℝ} (he : ε ≤ π / 4) (hd : δ ≤ π / 4)
    (hx : |x| ≤ ε) (hy : |y| ≤ δ) (s : ℝ) (hs : |s| = 1) :
    cos (ε + δ) + s * (sin x * cos δ + cos ε * sin y) ≤ term s x y := by
  obtain ⟨h₁, h₂, h₃⟩ := angle_control hx he
  obtain ⟨h₄, h₅, h₆⟩ := angle_control hy hd
  have hx' : 0 ≤ cos ε + s * sin x := by
    have h := neg_abs_le (s * sin x)
    rw [abs_mul, hs, one_mul] at h
    linarith
  have hy' : 0 ≤ cos y + s * sin y := by
    have h := neg_abs_le (s * sin y)
    rw [abs_mul, hs, one_mul] at h
    linarith
  have hp : sin x * sin y ≤ sin ε * sin δ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul h₂ h₅ (abs_nonneg _) ((abs_nonneg _).trans h₂)
  rw [term, cos_add, cos_add, sin_add]
  linear_combination hp + mul_nonneg (sub_nonneg.mpr h₁) hy' +
    mul_nonneg (sub_nonneg.mpr h₄) hx'

private theorem terms (a b : Bool → ℝ) :
    phaseScore (phaseA + a) (phaseB + b) = √2 / 2 *
      (term 1 (a false) (b false) + term (-1) (a false) (b true) +
       term (-1) (a true) (b false) + term 1 (a true) (b true)) := by
  simp only [phaseScore, Bell.bellS, Pi.add_apply, add_add_add_comm (phaseA _) _ (phaseB _)]
  simp only [phaseA, phaseB, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [show π / 2 + -π / 4 = π / 4 by ring, show π / 2 + π / 4 = π - π / 4 by ring,
    neg_div]
  simp only [cos_add (- (π / 4)), cos_add (π / 4), cos_add (π - π / 4), cos_neg,
    sin_neg, cos_pi_sub, sin_pi_sub, cos_pi_div_four, sin_pi_div_four, term]
  ring

/-- Each phase can vary independently within the specified station budget. -/
theorem phase_floor {ε δ : ℝ} (he : ε ≤ π / 4) (hd : δ ≤ π / 4)
    (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ ε) (hb : ∀ y, |b y| ≤ δ) :
    2 * √2 * cos (ε + δ) ≤ phaseScore (phaseA + a) (phaseB + b) := by
  rw [terms, show 2 * √2 * cos (ε + δ) = √2 / 2 * (4 * cos (ε + δ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linear_combination term_floor he hd (ha false) (hb false) 1 (by simp) +
    term_floor he hd (ha false) (hb true) (-1) (by simp) +
    term_floor he hd (ha true) (hb false) (-1) (by simp) +
    term_floor he hd (ha true) (hb true) 1 (by simp)

/-- At constant phase offsets the reduction factor is exactly the cosine of
their sum. This gives the lower bound with equality for same-sign extremes. -/
theorem phase_offset (ε δ : ℝ) :
    phaseScore (phaseA + fun _ => ε) (phaseB + fun _ => δ) = 2 * √2 * cos (ε + δ) := by
  rw [terms]
  unfold term
  ring

private theorem strict {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) π) :
    2 < 2 * √2 * cos θ ↔ θ < π / 4 := by
  have hπ : π / 4 ∈ Set.Icc (0 : ℝ) π :=
    ⟨by positivity, by linarith [pi_pos]⟩
  have he : 2 * √2 * cos (π / 4) = 2 := by
    rw [cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← strictAntiOn_cos.lt_iff_gt hπ h]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) * √2), he]

/-- Exact tolerance in the sum of the two phase budgets. -/
theorem path_robust_iff {ε δ : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) (π / 4))
    (hd : δ ∈ Set.Icc (0 : ℝ) (π / 4)) :
    (∀ a b : Bool → ℝ, (∀ x, |a x| ≤ ε) → (∀ y, |b y| ≤ δ) →
      2 < Fine.score (path (phaseA + a) (phaseB + b)).cell false false) ↔ ε + δ < π / 4 := by
  simp_rw [path_score]
  rw [← strict (θ := ε + δ) ⟨add_nonneg he.1 hd.1, by linarith [he.2, hd.2, pi_pos]⟩]
  constructor
  · intro h
    have hi := h (fun _ => ε) (fun _ => δ) (fun _ => (abs_of_nonneg he.1).le)
      (fun _ => (abs_of_nonneg hd.1).le)
    rwa [phase_offset] at hi
  · intro h a b ha hb
    exact h.trans_le (phase_floor he.2 hd.2 a b ha hb)

/-- The phase errors are twice the angular errors, with reversed orientation for Bob on Φ⁺. -/
theorem linear_shifted (a b : Bool → ℝ) :
    Fine.score (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b)).cell false false =
      phaseScore (phaseA + fun x => 2 * a x) (phaseB + fun y => -(2 * b y)) := by
  have ha : (fun x => 2 * (aliceAngle + a) x) = phaseA + fun x => 2 * a x := by
    funext x
    simp only [Pi.add_apply, aliceAngle]
    ring
  have hb : (fun y => bobPhase .phiPlus ((bobAngle .phiPlus + b) y)) =
      phaseB + fun y => -(2 * b y) := by
    funext y
    simp only [Pi.add_apply, bobAngle, bobPhase]
    ring
  rw [linear_score, ha, hb, parity, one_mul]

/-- For the Φ⁺ state, independent analyser errors affect the score at
twice the angular scale of the phase errors. -/
theorem linear_floor {ε δ : ℝ} (he : ε ≤ π / 8) (hd : δ ≤ π / 8)
    (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ ε) (hb : ∀ y, |b y| ≤ δ) :
    2 * √2 * cos (2 * (ε + δ)) ≤
      Fine.score (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b)).cell false false := by
  rw [linear_shifted, mul_add]
  apply phase_floor (by linarith) (by linarith)
  · intro x
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (ha x) (by norm_num)
  · intro y
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hb y) (by norm_num)

/-- The worst offsets for the Φ⁺ polarisation analyser have opposite signs. -/
theorem linear_offset (ε δ : ℝ) :
    Fine.score (linear .phiPlus (aliceAngle + fun _ => ε)
      (bobAngle .phiPlus + fun _ => -δ)).cell false false = 2 * √2 * cos (2 * (ε + δ)) := by
  rw [linear_shifted, phase_offset]
  ring_nf

/-- Exact tolerance in the sum of the two linear analyser budgets. -/
theorem linear_robust_iff {ε δ : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) (π / 8))
    (hd : δ ∈ Set.Icc (0 : ℝ) (π / 8)) :
    (∀ a b : Bool → ℝ, (∀ x, |a x| ≤ ε) → (∀ y, |b y| ≤ δ) →
      2 < Fine.score (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b)).cell
        false false) ↔ ε + δ < π / 8 := by
  have hi := strict (θ := 2 * (ε + δ)) ⟨by linarith [he.1, hd.1], by linarith [he.2, hd.2, pi_pos]⟩
  constructor
  · intro h
    simp_rw [linear_shifted] at h
    have hw := h (fun _ => ε) (fun _ => -δ) (fun _ => (abs_of_nonneg he.1).le)
      (fun _ => by rw [abs_neg, abs_of_nonneg hd.1])
    rw [phase_offset, show 2 * ε + -(2 * -δ) = 2 * (ε + δ) by ring, hi] at hw
    linarith
  · intro h a b ha hb
    have hbound := linear_floor he.2 hd.2 a b ha hb
    rw [linear_shifted] at hbound ⊢
    exact lt_of_lt_of_le (hi.mpr (by linarith)) hbound

end
end PhyslibQuantumOptics.PhotonCHSH
