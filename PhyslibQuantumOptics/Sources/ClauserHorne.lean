/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSH

/-!
# A Clauser–Horne test that keeps every trial

Each station has two settings and one designated output. Its bit is true
if that output clicks at least once. A missed trial contributes two false
bits. Counting each trial once gives a normalised law at every setting
pair. The marginals must be independent of the remote setting.

* `Law.local_ch` bounds the Clauser–Horne expression for stochastic
  local responses and a setting-independent hidden-state distribution.
* `Law.ch_eq` writes the same test using only four joint events in the
  Eberhard form, with a negative term for each of the two kinds of
  single detection at the crossed settings.
* `Law.winProb_eq` converts the expression to a game win probability
  when the four setting pairs are equally likely.

These are statements about one trial. Each station can use arbitrary
local detectors and local processing. The condition on the hidden-state
distribution matters even if the four marginal setting frequencies match.
-/

namespace PhyslibQuantumOptics.Eberhard

open MeasureTheory

noncomputable section

/-- A binary two-setting table with no signalling. True means that the
designated output clicked. False includes a miss. -/
structure Law where
  /-- Joint outcome probability given the settings. -/
  cell : Bool → Bool → Bool → Bool → ℝ
  /-- All four outcomes have nonnegative weight. -/
  nonneg : ∀ x y a b, 0 ≤ cell x y a b
  /-- Every trial contributes. -/
  total : ∀ x y, ∑ a, ∑ b, cell x y a b = 1
  /-- Alice's positive probability at each setting. -/
  alice : Bool → ℝ
  /-- Bob's positive probability at each setting. -/
  bob : Bool → ℝ
  /-- Alice's marginal is independent of Bob's setting. -/
  left : ∀ x y, ∑ b, cell x y true b = alice x
  /-- Bob's marginal is independent of Alice's setting. -/
  right : ∀ x y, ∑ a, cell x y a true = bob y

namespace Law

variable (p : Law)

/-- Each marginal probability on Alice's side is between zero and one. -/
theorem alice_mem (x : Bool) : p.alice x ∈ Set.Icc (0 : ℝ) 1 := by
  have hl := p.left x false
  have ht := p.total x false
  simp only [Fintype.sum_bool] at hl ht
  constructor <;> linarith [p.nonneg x false false false, p.nonneg x false false true,
    p.nonneg x false true false, p.nonneg x false true true]

/-- Each marginal probability on Bob's side is between zero and one. -/
theorem bob_mem (y : Bool) : p.bob y ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := p.right false y
  have ht := p.total false y
  simp only [Fintype.sum_bool] at hr ht
  constructor <;> linarith [p.nonneg false y false false, p.nonneg false y false true,
    p.nonneg false y true false, p.nonneg false y true true]

/-- The combination of positive coincidences in the Clauser–Horne test. -/
def pairs : ℝ :=
  p.cell false false true true + p.cell false true true true +
  p.cell true false true true - p.cell true true true true

/-- The Clauser–Horne expression for two binary settings. -/
def ch : ℝ := p.pairs - p.alice false - p.bob false

/-- Eberhard form. False includes both non-designated outcomes and losses,
so a single click can affect the test. -/
theorem ch_eq :
    p.ch = p.cell false false true true - p.cell false true true false -
      p.cell true false false true - p.cell true true true true := by
  have ha := p.left false true
  have hb := p.right true false
  simp only [Fintype.sum_bool] at ha hb
  unfold ch pairs
  linarith

/-- Win probability for uniformly sampled settings. The bits agree
at the first three setting pairs and disagree at the fourth for a win. -/
def winProb : ℝ :=
  (∑ s : Bool × Bool, ∑ a : Bool, ∑ b : Bool,
    if ((a ^^ b) == (s.1 && s.2)) then p.cell s.1 s.2 a b else 0) / 4

/-- Half the Clauser–Horne excess is the excess over three quarters. -/
theorem winProb_eq : p.winProb = 3 / 4 + p.ch / 2 := by
  have ht := p.total
  have ha := p.left
  have hb := p.right
  simp only [Fintype.sum_bool] at ht ha hb
  simp [winProb, Fintype.sum_prod_type, ch, pairs]
  linarith [ht false false, ht false true, ht true false,
    ha false false, ha false true, ha true false, ha true true,
    hb false false, hb false true, hb true false, hb true true]

/-- The same hidden-state measure supplies both local probabilities
and the product of those probabilities at every pair of settings. -/
def IsLocal : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Bool → Ω → ℝ),
    (∀ x, AEStronglyMeasurable (A x) μ) ∧ (∀ y, AEStronglyMeasurable (B y) μ) ∧
    (∀ x ω, A x ω ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ω, B y ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, p.alice x = ∫ ω, A x ω ∂μ) ∧ (∀ y, p.bob y = ∫ ω, B y ω ∂μ) ∧
    (∀ x y, p.cell x y true true = ∫ ω, A x ω * B y ω ∂μ)

/-- Independent outputs at each setting pair give a local model
with just one hidden state, since the marginals are already local. -/
theorem local_of_independent
    (h : ∀ x y, p.cell x y true true = p.alice x * p.bob y) : p.IsLocal := by
  refine ⟨Unit, ⊤, Measure.dirac (), inferInstance,
    fun x _ => p.alice x, fun y _ => p.bob y, fun _ => aestronglyMeasurable_const,
    fun _ => aestronglyMeasurable_const, fun x _ => p.alice_mem x, fun y _ => p.bob_mem y,
    ?_, ?_, ?_⟩ <;> simp [h]

private theorem signed_bound {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : |2 * z - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hz.1, hz.2]

open PhyslibQuantumMechanics.CHSH in
/-- Pointwise inequality for a single local response table, allowing
randomised responses with conditionally independent coins. -/
theorem point_ch {a b c d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    a * c + a * d + b * c - b * d ≤ a + c := by
  have h := (abs_le.mp (abs_chsh_le_two (signed_bound ha) (signed_bound hb)
    (signed_bound hc) (signed_bound hd))).2
  unfold chsh at h
  linarith

/-- Conditional probabilities are integrable against any hidden-state law. -/
theorem integrable_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ := by
  refine Integrable.of_bound hf 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]
  exact (h ω).2

/-- Clauser–Horne for arbitrary probability spaces. All four setting
pairs refer to the same hidden-state distribution. -/
theorem local_ch (h : p.IsLocal) : p.ch ≤ 0 := by
  obtain ⟨Ω, m, μ, hμ, A, B, ma, mb, ha, hb, sa, sb, sc⟩ := h
  have ip (x y : Bool) : Integrable (fun ω => A x ω * B y ω) μ := by
    refine integrable_response ((ma x).mul (mb y)) fun ω => ?_
    exact ⟨mul_nonneg (ha x ω).1 (hb y ω).1,
      (mul_le_of_le_one_right (ha x ω).1 (hb y ω).2).trans (ha x ω).2⟩
  have i₀₀ := ip false false
  have i₀₁ := ip false true
  have i₁₀ := ip true false
  have i₁₁ := ip true true
  have ia := integrable_response (ma false) (ha false)
  have ib := integrable_response (mb false) (hb false)
  have hle := integral_mono (((i₀₀.add i₀₁).add i₁₀).sub i₁₁) (ia.add ib)
    (fun ω => point_ch (ha false ω) (ha true ω) (hb false ω) (hb true ω))
  rw [integral_sub' ((i₀₀.add i₀₁).add i₁₀) i₁₁, integral_add' (i₀₀.add i₀₁) i₁₀,
    integral_add' i₀₀ i₀₁, integral_add' ia ib] at hle
  simp only [ch, pairs, sc, sa, sb]
  linarith

/-- Uniform setting pairs give a ceiling of three quarters for local laws. -/
theorem local_win (h : p.IsLocal) : p.winProb ≤ 3 / 4 := by
  rw [winProb_eq]
  linarith [p.local_ch h]

end Law

end
end PhyslibQuantumOptics.Eberhard
