/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.OpticalTable
import PhyslibQuantumMechanics.Nonlocality.CHSHPower

/-!
# Monitoring a Bell test with unequal optical detectors

Start with capital one. A win multiplies it by 1 + 1/104 and a loss
by 1 − 3/104. Reject the local null when capital first reaches 20.

* `optical_false_alarm` bounds the probability of ever rejecting at 5%
  under conditional locality and uniformly random setting pairs, even
  with arbitrary memory.
* `example_miss` bounds the probability of no rejection by 21,745 trials
  at 5% under independent repetitions of `exampleLaw`, including signal
  loss, background and all missed trials.
* `example_minimum` proves 21,745 is the smallest count certified by
  the reciprocal-moment bound for this win advantage, threshold and
  example law over all constant stakes in [0,1). Other tests or sharper
  tail estimates can give different budgets.

The power calculation uses one pair per herald with amplitude ratio 1/3,
efficiencies 95% and 90%, background probabilities 1/10000 and 1/5000
and uniformly sampled settings. It requires no randomisation of the
test. The false-alarm calculation is independent of this source model.
-/

namespace PhyslibQuantumOptics.Eberhard

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH

noncomputable section

/-- The mean reciprocal factor for any optical record law and fixed stake.
Only the uniform-setting win probability is needed for this statistic. -/
theorem Law.reciprocal_eq (p : Law) (b : ℝ) :
    (∫ z, (1 + b * advantage (1 / 4) z)⁻¹ ∂p.records) =
      p.winProb * (1 + b / 4)⁻¹ + (1 - p.winProb) * (1 - 3 * b / 4)⁻¹ := by
  have h (z) : (1 + b * advantage (1 / 4) z)⁻¹ =
      score z * (1 + b / 4)⁻¹ + (1 - score z) * (1 - 3 * b / 4)⁻¹ := by
    unfold advantage score
    split <;> ring_nf
  simp_rw [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_mul_const, integral_sub Integrable.of_finite Integrable.of_finite, p.records_score]
  simp

/-- Exact one-trial mean reciprocal in the chosen optical design. -/
theorem example_reciprocal :
    (∫ z, (1 + (1 / 26 : ℝ) * advantage (1 / 4) z)⁻¹ ∂exampleLaw.records) =
      151458262319 / 151500000000 := by
  rw [Law.reciprocal_eq, example_exact]
  norm_num

/-- A rational lower bound on that same moment, uniform over all
constant stakes allowed by the reciprocal argument. -/
theorem example_reciprocal_floor (b : ℝ) (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    0.9997245 ≤ ∫ z, (1 + b * advantage (1 / 4) z)⁻¹ ∂exampleLaw.records := by
  rw [Law.reciprocal_eq, example_exact]
  have h₁ : 0 < 1 + b / 4 := by linarith [hb.1]
  have h₂ : 0 < 1 - 3 * b / 4 := by linarith [hb.2]
  have h₃ : 0 < 4 + b := by linarith
  have h₄ : 0 < 4 - b * 3 := by linarith
  field_simp
  nlinarith only [sq_nonneg (1199669400 * b - 45991859)]

-- Small rational enclosures avoid expanding a power with a five-digit
-- exponent. Every instance of multiplication is checked exactly.
private def Bounds (n : ℕ) (lo hi : ℝ) : Prop :=
  lo ≤ (0.9997245 : ℝ)^n ∧ (0.999724504 : ℝ)^n ≤ hi

private theorem raiseBounds {n : ℕ} {l u : ℝ} (h : Bounds n l u)
    (k : ℕ) (a b : ℝ) (hp : 0 ≤ l) (ha : a ≤ l^k) (hb : u^k ≤ b) :
    Bounds (n * k) a b := by
  unfold Bounds
  rw [pow_mul, pow_mul]
  exact ⟨ha.trans (pow_le_pow_left₀ hp h.1 k),
    (pow_le_pow_left₀ (by positivity) h.2 k).trans hb⟩

private theorem nextBounds {n : ℕ} {l u : ℝ} (h : Bounds n l u)
    (a b : ℝ) (ha : a ≤ l * 0.9997245) (hb : u * 0.999724504 ≤ b) :
    Bounds (n + 1) a b := by
  unfold Bounds
  rw [pow_succ, pow_succ]
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right h.1 (by norm_num)),
    (mul_le_mul_of_nonneg_right h.2 (by norm_num)).trans hb⟩

private theorem budget_bounds : Bounds 21744 0.0025004168 0.0025006361 := by
  have h₁ : Bounds 1 0.9997245 0.999724504 := by norm_num [Bounds]
  have h₅ := raiseBounds h₁ 5 0.9986232587 0.9986232788 (by norm_num) (by norm_num) (by norm_num)
  have h₂₅ := raiseBounds h₅ 5 0.9931352215 0.9931353216 (by norm_num) (by norm_num) (by norm_num)
  have h₁₅₀ := raiseBounds h₂₅ 6 0.9595117698 0.9595123502 (by norm_num) (by norm_num) (by norm_num)
  have h₁₅₁ := nextBounds h₁₅₀ 0.9592474243 0.9592480084 (by norm_num) (by norm_num)
  have h₁₃₅₉ := raiseBounds h₁₅₁ 9 0.6876631869 0.6876669555 (by norm_num) (by norm_num) (by norm_num)
  exact raiseBounds h₁₃₅₉ 16 _ _ (by norm_num) (by norm_num) (by norm_num)

private theorem budget_upper {n : ℕ} (h : Bounds n 0.0025004168 0.0025006361) :
    20 * (0.999724504 : ℝ)^(n+1) ≤ 1 / 20 := by
  have hh : Bounds (n+1) 0.0024997279 0.0024999472 :=
    nextBounds h _ _ (by norm_num) (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0 : ℝ) ≤ 20)) (by norm_num)

/-- At the chosen stake the reciprocal inequality certifies the desired
tail bound without rounding the one-step expectation downwards. -/
theorem example_budget :
    20 * (151458262319 / 151500000000 : ℝ)^21745 ≤ 1 / 20 := by
  refine le_trans ?_ (budget_upper budget_bounds)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

private theorem obstruction {n m : ℕ} {r : ℝ} (hr : 0.9997245 ≤ r)
    (h : 20 * r^n ≤ 1 / 20) (hn : n ≤ m)
    (hm : Bounds m 0.0025004168 0.0025006361) : False := by
  have hlt : (1 : ℝ) / 20 < 20 * (0.9997245 : ℝ)^m :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 20 < 20 * 0.0025004168)
      (mul_le_mul_of_nonneg_left hm.1 (by norm_num))
  have h₀ : 0 ≤ (0.9997245 : ℝ) := by norm_num
  have h₁ := pow_le_pow_of_le_one h₀ (by norm_num) hn
  have h₂ := h₁.trans (pow_le_pow_left₀ h₀ hr n)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 20)
  exact not_lt_of_ge (h₃.trans h) hlt

/-- No smaller count satisfies the same sufficient reciprocal-moment
inequality at threshold 20, for any fixed fraction b in [0,1). This
does not lower-bound the actual miss probability of the test. -/
theorem example_minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : 20 * (∫ z, (1 + b * advantage (1 / 4) z)⁻¹ ∂exampleLaw.records)^n ≤ 1 / 20) :
    21745 ≤ n := by
  by_contra! hn
  exact obstruction (example_reciprocal_floor b hb) h (m := 21744) (by omega) budget_bounds

/-- For a local sequence with conditionally uniform settings the chance
of ever reaching 20 is at most 5%, regardless of memory or stopping. -/
theorem optical_false_alarm {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Run F) (h : R.Local μ (1 / 4)) :
    μ.real {ω | ∃ n, 20 ≤ R.evidence
      (constantStake F (1 / 26) (by norm_num)) (advantage (1 / 4)) n ω} ≤ 1 / 20 :=
  R.anytime _ (by norm_num) h (by norm_num)

/-- Independent repetitions of any local optical table also satisfy
the crossing bound. Here the strategy may use all previous records. -/
theorem Law.stream_false_alarm (p : Law) (h : p.IsLocal) (b : Strategy (past Record)) :
    (Measure.infinitePi (fun _ : ℕ => p.records)).real
      {ω | ∃ i, 20 ≤ (readStream (measurable_id (α := Record))).evidence
        b (advantage (1 / 4)) i ω} ≤ 1 / 20 := by
  let R := readStream (measurable_id (α := Record))
  have hx := advantage_abs (ℓ := 1 / 4) (by norm_num)
  refine ville (R.test b hx ?_) (capital_zero _) (R.bounded b hx).capital_nonneg (by norm_num)
  intro i
  have hm : (∫ z, advantage (1 / 4) z ∂p.records) ≤ 0 := by
    unfold advantage
    rw [integral_sub Integrable.of_finite Integrable.of_finite, p.records_score]
    simpa using (show p.winProb - (1 - 1 / 4) ≤ 0 by linarith [p.local_win h])
  filter_upwards [fresh_mean p.records i (measurable_of_finite (advantage (1 / 4)))] with ω hω
  exact hω.le.trans hm

/-- A product source and independent detector channels give a concrete
null experiment for the same strategy as the asymmetric alternative. -/
theorem product_false_alarm (A B : Counter) :
    (Measure.infinitePi (fun _ : ℕ => ((source 0).read A B).records)).real
      {ω | ∃ i, 20 ≤ (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) (1 / 26) (by norm_num)) (advantage (1 / 4)) i ω} ≤ 1 / 20 :=
  Law.stream_false_alarm _ (product_local A B) _

/-- Independent repetitions of the asymmetric, noisy optical example
give a miss probability of at most 5% by trial 21,745. -/
theorem example_miss :
    (Measure.infinitePi (fun _ : ℕ => exampleLaw.records)).real
      {ω | ∀ i ≤ 21745, (readStream (measurable_id (α := Record))).evidence
        (constantStake (past Record) (1 / 26) (by norm_num)) (advantage (1 / 4)) i ω < 20}
        ≤ 1 / 20 := by
  refine le_trans (stream_power exampleLaw.records measurable_id
    (advantage_abs (ℓ := 1 / 4) (by norm_num)) (b := 1 / 26) (by norm_num)
    (c := 20) (by norm_num) (r := 151458262319 / 151500000000)
    (by norm_num) example_reciprocal.le 21745) example_budget

end
end PhyslibQuantumOptics.Eberhard
