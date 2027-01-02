/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityBell
import PhyslibQuantumOptics.Sources.OpticalTable
import PhyslibQuantumMechanics.Nonlocality.CHSHWeights

/-!
# Independent dropout of parity records

Each station reports its ideal parity bit with a fixed probability.
Otherwise it reports even (+1). The dropout flags are independent of
the state, settings, outcomes and one another. This model concerns
loss of a whole parity record after analysis. Absorption of individual
photons before analysis would require a different channel.

The coefficients of the single-station terms depend on both retention
probabilities. These terms are nonnegative for the squeezed Gaussian.
The high-retention example therefore admits a simple lower bound
using just the ideal score. At low retention all four upper CHSH
bounds follow by relabelling the Clauser–Horne efficiency bound.
-/

namespace PhyslibQuantumOptics.CV.Parity

open PhyslibQuantumMechanics Eberhard

noncomputable section

variable (r : ℝ) (u v : Bool → ℝ) (p q : Set.Icc (0:ℝ) 1)

/-- Send the odd bit through the existing binary click channel. -/
def law : Law where
  cell := table r u v
  nonneg := (valid r u v).1
  total := (valid r u v).2
  alice x := (1 + sign true * marginal r (u x)) / 2
  bob y := (1 + sign true * marginal r (v y)) / 2
  left x y := row r u v x y true
  right x y := column r u v x y true

/-- Each missing record is assigned even parity. Both settings are
retained, including when both parity records are missing. -/
def recorded : Fine.Table :=
  ((law r u v).read (.clean p.val p.property) (.clean q.val q.property)).cell

theorem recorded_valid : Fine.Valid (recorded r u v p q) := Law.valid _

theorem recorded_no_signal : Fine.NoSignalling (recorded r u v p q) := Law.noSignalling _

/-- Sum over the four possible combinations of record availability. -/
theorem recorded_cell (x y a b : Bool) :
    recorded r u v p q x y a b =
      p.val * q.val * table r u v x y a b +
      p.val * (1 - q.val) * (if b then 0 else (1 + sign a * marginal r (u x)) / 2) +
      (1 - p.val) * q.val * (if a then 0 else (1 + sign b * marginal r (v y)) / 2) +
      (1 - p.val) * (1 - q.val) * (if a || b then 0 else 1) := by
  change (law r u v).observed _ _ x y a b = _
  cases a <;> cases b <;>
    simp [Law.observed, Counter.kernel, Counter.response, Counter.gain, Counter.clean,
      law, cell, sign] <;> ring

theorem recorded_ideal : recorded r u v 1 1 = table r u v := by
  funext x y a b
  simp [recorded_cell]

/-- Conditional on both reports being available, all ideal cells
reappear even at arbitrarily low positive retention. -/
theorem retained_cell (hp : 0 < p.val) (hq : 0 < q.val) (x y a b : Bool) :
    p.val * q.val * table r u v x y a b /
      (∑ i, ∑ j, p.val * q.val * table r u v x y i j) = table r u v x y a b := by
  rw [show (∑ i, ∑ j, p.val * q.val * table r u v x y i j) = p.val * q.val by
    simp only [← Finset.mul_sum, (valid r u v).2, mul_one]]
  exact mul_div_cancel_left₀ _ (mul_pos hp hq).ne'

theorem recorded_corr (x y : Bool) :
    Fine.corr (recorded r u v p q) x y =
      p.val * q.val * joint r (u x) (v y) +
      p.val * (1 - q.val) * marginal r (u x) +
      (1 - p.val) * q.val * marginal r (v y) + (1 - p.val) * (1 - q.val) := by
  rw [← corr r u v x y]
  simp [Fine.corr, recorded_cell, sign]
  ring

/-- The single-station terms use precisely the two settings opposite
the negative term in the signed CHSH combination. -/
theorem recorded_score (x y : Bool) :
    Fine.score (recorded r u v p q) x y =
      p.val * q.val * Fine.score (table r u v) x y +
      2 * p.val * (1 - q.val) * marginal r (u x) +
      2 * (1 - p.val) * q.val * marginal r (v y) + 2 * (1 - p.val) * (1 - q.val) := by
  simp only [Fine.score, recorded_corr, corr]
  ring

private theorem marginal_pos (a : ℝ) : 0 < marginal r a :=
  mul_pos (inv_pos.mpr (A_pos r)) (Real.exp_pos _)

/-- At least 99% retention on both arms preserves a score of 2.2
whenever the chosen ideal settings give at least 2.26. -/
theorem score_floor (hp : 99/100 ≤ p.val) (hq : 99/100 ≤ q.val)
    (hs : 226/100 ≤ Fine.score (table r u v) false false) :
    22/10 ≤ Fine.score (recorded r u v p q) false false := by
  rw [recorded_score]
  have hp' := p.property.1
  have hq' := q.property.1
  have hp₀ := sub_nonneg.mpr p.property.2
  have hq₀ := sub_nonneg.mpr q.property.2
  have hm := marginal_pos r (u false)
  have hn := marginal_pos r (v false)
  have hpair := mul_le_mul hp hq (by norm_num) hp'
  have hgood := mul_le_mul hpair hs (by norm_num) (mul_nonneg hp' hq')
  exact ((by norm_num : (22:ℝ)/10 ≤ 99/100 * (99/100) * (226/100)).trans hgood).trans
    (((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))

theorem win_floor (hp : 99/100 ≤ p.val) (hq : 99/100 ≤ q.val)
    (hs : 226/100 ≤ Fine.score (table r u v) false false) :
    31/40 ≤ CHSH.Settings.uniform.game (recorded r u v p q) := by
  rw [CHSH.Settings.uniform_game (recorded_valid ..)]
  linarith [score_floor r u v p q hp hq hs]

private theorem recorded_nonneg (x y : Bool) :
    0 ≤ Fine.corr (recorded r u v p q) x y := by
  rw [recorded_corr]
  have hp := p.property.1
  have hq := q.property.1
  have hp₀ := sub_nonneg.mpr p.property.2
  have hq₀ := sub_nonneg.mpr q.property.2
  have hm := marginal_pos r (u x)
  have hn := marginal_pos r (v y)
  have hj := (joint_mem r (u x) (v y)).1
  positivity

private theorem recorded_le (x y : Bool) :
    Fine.corr (recorded r u v p q) x y ≤ 1 := by
  have ht := (recorded_valid r u v p q).2 x y
  have hn := (recorded_valid r u v p q).1 x y
  simp only [Fintype.sum_bool] at ht
  unfold Fine.corr
  linarith [hn false true, hn true false]

private theorem dropout_bound (h : 3 * p.val * q.val ≤ p.val + q.val) :
    Fine.score (recorded r u v p q) false false ≤ 2 := by
  unfold recorded
  rw [Law.score_eq]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    ((law r u v).no_violation _ _ h))

/-- At equal retention this includes all efficiencies up to 2/3.
The conclusion is locality of the entire recorded table. -/
theorem dropout_local (h : 3 * p.val * q.val ≤ p.val + q.val) :
    recorded r u v p q ∈ Fine.localPolytope := by
  refine Fine.mem_localPolytope_iff.mpr ⟨recorded_valid .., recorded_no_signal .., ?_⟩
  intro x y
  rw [abs_le]
  constructor
  · unfold Fine.score
    have hn := recorded_nonneg r u v p q
    linarith [hn x y, hn x (!y), hn (!x) y, recorded_le r u v p q (!x) (!y)]
  · let f : Bool → ℝ := fun i => if i then u (!x) else u x
    let g : Bool → ℝ := fun j => if j then v (!y) else v y
    have hb := dropout_bound r f g p q h
    simpa only [Fine.score, recorded_corr, f, g, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] using hb

end
end PhyslibQuantumOptics.CV.Parity
