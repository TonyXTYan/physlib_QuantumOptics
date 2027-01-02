/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityExample
import PhyslibQuantumOptics.Sources.ParityReadout

/-!
# A win margin with unequal parity record retention

A missing record is assigned even parity. When exactly one record is
missing, the positive single-mode mean of the other arm contributes
to the score. Keeping both of these terms improves the uniform game
guarantee for the finite displaced-parity example.
-/

namespace PhyslibQuantumOptics.CV.Parity

open PhyslibQuantumMechanics Real
noncomputable section

/-- Single-arm bias on the two inner settings. -/
theorem inner_margin :
    31/68 ≤ marginal squeeze (alice squeeze width false) ∧
    31/68 ≤ marginal squeeze (bob squeeze width false) := by
  have ha : A squeeze = 17/8 := by
    rw [A, squeeze, cosh_eq, exp_neg, two_mul, exp_add, exp_log (by norm_num)]
    norm_num
  have hlog : 0 ≤ log (32/31) := log_nonneg (by norm_num)
  have hc : alice squeeze width false ^ 2 = log (32/31) / 2 := by
    simp only [alice, Bool.false_eq_true, ↓reduceIte, spacing, width, squeeze, exp_neg,
      exp_log (by norm_num : (0:ℝ) < 2), div_pow, neg_sq, mul_pow,
      sq_sqrt (show 0 ≤ 2 * (4 * log (32/31)) by linarith)]
    ring
  have he : 31/32 ≤ exp (-(log (32/31)/2)/(17/8)) := by
    calc
      (31:ℝ)/32 = exp (-log (32/31)) := by
        rw [exp_neg, exp_log (by norm_num)]
        norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  simp only [marginal, bob, neg_sq, ha, hc, and_self]
  linarith

/-- Score floor on the rectangle of allowed retention probabilities.
Both efficiencies refer to whole parity records after the analysis. -/
theorem margin_score {p q : Set.Icc (0:ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val) :
    281/125 ≤ Fine.score (design p q) false false := by
  have hs : 226829/100000 ≤ Fine.score sample false false := by
    rw [sample_score]
    norm_num
  have h₁ := p.property.1
  have h₂ := q.property.1
  have h₃ := sub_nonneg.mpr p.property.2
  have h₄ := sub_nonneg.mpr q.property.2
  have hboth := mul_le_mul_of_nonneg_left hs (mul_nonneg h₁ h₂)
  have hl := mul_le_mul_of_nonneg_left inner_margin.1
    (show 0 ≤ 2 * p.val * (1-q.val) by positivity)
  have hr := mul_le_mul_of_nonneg_left inner_margin.2
    (show 0 ≤ 2 * (1-p.val) * q.val by positivity)
  have hc := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
  rw [design, recorded_score]
  unfold sample at hboth
  linarith only [hboth, hl, hr, hp, hq, hc]

/-- All-trial uniform game floor with at least 99% and 99.5% independent
record retention on the respective arms. -/
theorem margin {p q : Set.Icc (0:ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val) :
    781/1000 ≤ CHSH.Settings.uniform.game (design p q) := by
  rw [CHSH.Settings.uniform_game (design_valid ..)]
  linarith only [margin_score hp hq]

end
end PhyslibQuantumOptics.CV.Parity
