/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityBell

/-!
# How little squeezing suffices for ideal displaced parity?

Keep one centre at zero on each arm. Separate the other centres from
zero by √t, with the relative sign chosen according to the pump.
The elementary exponential bounds give an explicit interval of squared
displacements witnessing a violation at every nonzero squeezing.
The interval is sufficient and makes no claim of optimality. The result
assumes perfect parity decisions on all preparations.
-/

namespace PhyslibQuantumOptics.CV.Parity

open PhyslibQuantumMechanics Real
noncomputable section

/-- Alice measures at zero and √t. -/
def smallAlice (t : ℝ) (x : Bool) : ℝ := if x then sqrt t else 0

/-- Bob measures at zero and at distance √t, using opposite centres for
positive squeezing and equal centres for negative squeezing. -/
def smallBob (r t : ℝ) (y : Bool) : ℝ :=
  if y then (if 0 ≤ B r then -sqrt t else sqrt t) else 0

/-- Exact score of the four settings on the full record. -/
theorem small_score (r t : ℝ) (ht : 0 ≤ t) :
    Fine.score (table r (smallAlice t) (smallBob r t)) false false =
      1 + 2 * exp (-(A r*t)) - exp (-(2 * (A r + |B r|) * t)) := by
  rw [score]
  have hc : quad r (sqrt t) (smallBob r t true) = 2 * (A r + |B r|) * t := by
    by_cases h : 0 ≤ B r
    · simp only [smallBob, ↓reduceIte, h, quad, neg_sq, sq_sqrt ht, abs_of_nonneg h]
      linear_combination 2 * B r * sq_sqrt ht
    · simp only [smallBob, ↓reduceIte, h, quad, sq_sqrt ht, abs_of_neg (not_le.mp h)]
      linear_combination -2 * B r * sq_sqrt ht
  have hb : smallBob r t true ^ 2 = t := by
    by_cases h : 0 ≤ B r <;> simp [smallBob, h, sq_sqrt ht]
  simp only [joint, Bool.not_false, Bool.false_eq_true, smallAlice, ↓reduceIte, hc]
  rw [show smallBob r t false = 0 from rfl]
  simp only [quad, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, mul_zero, zero_mul,
    sub_zero, neg_zero, exp_zero, hb, sq_sqrt ht]
  ring

/-- A sufficient upper limit on the squared displacement. -/
def window (r : ℝ) := |B r| / (2 * A r * (A r + |B r|))

theorem window_pos {r : ℝ} (hr : r ≠ 0) : 0 < window r := by
  have hb : 0 < |B r| := abs_pos.mpr (sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hr))
  have ha := A_pos r
  unfold window
  positivity

/-- Every squared displacement inside the window works. The bound uses
exp(−x) ≥ 1−x for each positive term and exp(−y) ≤ 1/(1+y) for the
subtracted term. -/
theorem small_violation (r t : ℝ) (ht : 0 < t) (hw : t < window r) :
    2 < Fine.score (table r (smallAlice t) (smallBob r t)) false false := by
  rw [small_score _ _ ht.le]
  have ha := A_pos r
  have hb := abs_nonneg (B r)
  have hh := (lt_div_iff₀ (by positivity : 0 < 2*A r*(A r + |B r|))).mp hw
  let y := 2 * (A r + |B r|) * t
  have hy : 0 < y + 1 := by dsimp only [y]; positivity
  have hhigh : exp (-y) ≤ 1 / (y + 1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hy (add_one_le_exp y)
  have hstrict : 1 / (y + 1) < 1 - 2 * (A r * t) := by
    rw [div_lt_iff₀ hy]
    dsimp only [y]
    linear_combination 2 * t * hh
  have hlo := add_one_le_exp (-(A r * t))
  change 2 < 1 + 2 * exp (-(A r*t)) - exp (-y)
  linarith

/-- Nonzero squeezing is necessary and sufficient for a violation with
some pair of real centres per station. -/
theorem violation_iff (r : ℝ) :
    (∃ u v : Bool → ℝ, 2 < Fine.score (table r u v) false false) ↔ r ≠ 0 := by
  constructor
  · rintro ⟨u,v,h⟩ rfl
    exact h.not_ge ((local_iff ..).mp (vacuum_local u v) false false)
  · intro hr
    have hw := window_pos hr
    exact ⟨_, _, small_violation r (window r / 2) (by positivity) (by linarith)⟩

/-- The same criterion using locality of the whole probability table. -/
theorem nonlocal_iff (r : ℝ) :
    (∃ u v : Bool → ℝ, table r u v ∉ Fine.localPolytope) ↔ r ≠ 0 := by
  constructor
  · rintro ⟨u,v,h⟩ rfl
    exact h (vacuum_local u v)
  · intro h
    obtain ⟨u,v,huv⟩ := (violation_iff r).mpr h
    exact ⟨u,v,fun hv => huv.not_ge ((local_iff ..).mp hv false false)⟩

end
end PhyslibQuantumOptics.CV.Parity
