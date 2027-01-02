/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A family of displaced parity settings approaching the CHSH supremum

Four equally spaced reflection centres alternate between the two
stations. The spacing shrinks like exp(−r). Three cross-station
distances are one spacing and the fourth is three spacings. The
finite-squeezing correction affects only the two outer adjacent
pairs. All limits below use normalised states at finite r.
-/

namespace PhyslibQuantumOptics.CV

open Real Filter Topology
noncomputable section

/-- Spacing in position units, parametrised by the negative logarithm
of the central correlation. -/
def spacing (r w : ℝ) : ℝ := √(2*w) * exp (-r)

/-- First station, with the zero setting nearer to the origin. -/
def alice (r w : ℝ) (x : Bool) : ℝ :=
  if x then 3 * spacing r w / 2 else -spacing r w / 2

/-- Second station reflects the two first-station settings through zero. -/
def bob (r w : ℝ) (y : Bool) : ℝ := -alice r w y

private theorem scaled (r w : ℝ) (hw : 0 ≤ w) :
    exp (2*r) * spacing r w ^ 2 = 2*w ∧
    exp (-(2*r)) * spacing r w ^ 2 = 2*w * exp (-(4*r)) := by
  have h : spacing r w ^ 2 = 2*w * exp (-(2*r)) := by
    rw [spacing, mul_pow, sq_sqrt (by positivity), pow_two, ← exp_add]
    ring_nf
  rw [h, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one, mul_left_comm,
    ← exp_add]
  exact ⟨rfl, by ring_nf⟩

private theorem grid (r w : ℝ) (hw : 0 ≤ w) (a b : ℝ) :
    quad r (a * spacing r w) (b * spacing r w) =
      ((a-b)^2 + (a+b)^2 * exp (-(4*r))) * w := by
  rw [diagonal, ← add_mul, ← sub_mul, mul_pow, mul_pow]
  obtain ⟨hu,hv⟩ := scaled r w hw
  rw [mul_left_comm (exp (2*r)), hu, mul_left_comm (exp (-(2*r))), hv]
  ring

/-- Complete four-setting CHSH expression at finite squeezing. -/
theorem layout_score (r w : ℝ) (hw : 0 ≤ w) :
    joint r (alice r w false) (bob r w false) + joint r (alice r w false) (bob r w true)
      + joint r (alice r w true) (bob r w false) - joint r (alice r w true) (bob r w true) =
    exp (-w) + 2 * exp (-(1 + 4 * exp (-(4*r))) * w) - exp (-(9*w)) := by
  have h₀ : alice r w false = (-1/2) * spacing r w := by simp [alice]; ring
  have h₁ : alice r w true = (3/2) * spacing r w := by simp [alice]; ring
  simp only [joint, bob, h₀, h₁, ← neg_mul, grid r w hw]
  ring_nf

/-- With the optimal asymptotic spacing these physical scores tend to
(8/3)·3^(−1/8). The sequence uses increasing, finite squeezing. -/
theorem layout_limit :
    let w := log 3 / 8
    Tendsto (fun r =>
      joint r (alice r w false) (bob r w false) + joint r (alice r w false) (bob r w true)
        + joint r (alice r w true) (bob r w false) - joint r (alice r w true) (bob r w true))
      atTop (𝓝 ((8/3) * exp (-(log 3)/8))) := by
  intro w
  have hw : 0 ≤ w := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  simp_rw [layout_score _ _ hw]
  have ht : Tendsto (fun r : ℝ => exp (-(4*r))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 4) tendsto_id))
  have hk : exp (-(9*w)) = exp (-w) / 3 := by
    rw [show -(9*w) = -w + -(log 3) by dsimp [w]; ring,
      exp_add, exp_neg (log 3), exp_log (by norm_num), div_eq_mul_inv]
  have hs := (show Continuous (fun t : ℝ =>
    exp (-w) + 2 * exp (-(1+4*t)*w) - exp (-(9*w))) by fun_prop).continuousAt.tendsto.comp ht
  simp only [Function.comp_def, mul_zero, add_zero, neg_one_mul] at hs
  convert hs using 2
  rw [hk, neg_div]
  dsimp [w]
  ring

/-- A finite implementation with an exact rational score. -/
theorem layout_sample :
    let r := log 2
    let w := 4 * log (32/31)
    joint r (alice r w false) (bob r w false) + joint r (alice r w false) (bob r w true)
      + joint r (alice r w true) (bob r w false) - joint r (alice r w true) (bob r w true) =
    (31/32)^4 + 2 * (31/32)^5 - (31/32)^36 := by
  intro r w
  have hw : 0 ≤ w := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have h : exp (-(4*r)) = 1/16 := by
    have hp := exp_nat_mul (log 2) 4
    norm_num [exp_log] at hp
    rw [exp_neg, hp]
    norm_num
  have hp (n : ℕ) : exp (n * (-log (32/31))) = (31/32)^n := by
    rw [exp_nat_mul, exp_neg, exp_log (by norm_num)]
    norm_num
  rw [layout_score _ _ hw, h,
    show -w = (↑(4:ℕ) : ℝ) * -log (32/31) by dsimp [w]; norm_num,
    show -(1+4*(1/16:ℝ)) * w = (↑(5:ℕ) : ℝ) * -log (32/31) by dsimp [w]; norm_num; ring,
    show -(9*w) = (↑(36:ℕ) : ℝ) * -log (32/31) by dsimp [w]; norm_num; ring,
    hp, hp, hp]

end
end PhyslibQuantumOptics.CV
