/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.DrivenFluorescence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Antibunching and fluctuations in a counting window

## Overview

A single emitter has zero ideal coincidence at zero delay. That fact
alone does not determine the variance of the number of counts in a long
window. The integrated correlation does. With the laser sufficiently far
from resonance, a two-level emitter has excess count noise even though
it is perfectly antibunched at the origin.

## Key results

* `mandel_eq` expresses the finite-window Mandel parameter in terms of
  the cumulative excess following one count.
* `mandel_bound` certifies its error at any duration T > 0.
* `mandel_limit` and `limit_range` give the closed form and the bounds
  −3/4 ≤ Q∞ < 1/4.
* `minimum_iff` identifies the unique minimiser up to the sign of the drive.

## Hypotheses

Use the stationary ideal photon-counting regression model. In a
window of duration T the first moment is the rate times T, and the
second factorial moment is the integral of the ordered pair density
over distinct times. The companion CountLaw module derives these
moments for an ideal quantum jump count in one window. Neither
result assumes a detector model with inefficiency or dead time.
The drive is nonzero, Γ > 0 and all frequencies are angular.
-/

namespace PhyslibQuantumOptics.Fluorescence
open PhyslibQuantumMechanics.AtomicPhysics Real Filter Topology
open intervalIntegral
noncomputable section

/-- Predicted second factorial moment E[N(N−1)]. Integrate first over
the delay since the earlier photon and then over the later time.
The two orderings have equal weight. -/
def factorialMoment (Γ Δ Ω T : ℝ) :=
  2 * ∫ t in (0 : ℝ)..T, ∫ u in (0 : ℝ)..t, single Γ Δ Ω ^ 2 * correlation Γ Δ Ω u

/-- Mandel parameter (Var N − E N) / E N under the stated model for the moments. -/
def mandel (Γ Δ Ω T : ℝ) :=
  (factorialMoment Γ Δ Ω T - (single Γ Δ Ω * T) ^ 2) / (single Γ Δ Ω * T)

/-- Limiting Mandel parameter for a long observation. -/
def longQ (Γ Δ Ω : ℝ) := 2 * excess Γ Δ Ω

variable {Γ Δ Ω T : ℝ}

/-- The population ratio is continuous in the delay at every detuning. -/
theorem correlation_continuous (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    Continuous (correlation Γ Δ Ω) := by
  rw [funext (correlation_population hΓ Δ hΩ)]
  exact (continuous_iff_continuousAt.mpr
    (fun t => ((recovery_bloch hΓ Δ Ω).dp t).continuousAt)).div_const _

/-- The accumulated conditional excess is continuous in the window duration. -/
theorem surplus_continuous (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    Continuous (surplus Γ Δ Ω) :=
  continuous_primitive (fun _ _ => (continuous_const.mul
    ((correlation_continuous hΓ Δ hΩ).sub continuous_const)).intervalIntegrable _ _) 0

private theorem pair_integral {g : ℝ → ℝ} (hg : Continuous g) (r t : ℝ) :
    (∫ u in (0 : ℝ)..t, r ^ 2 * g u) =
    r * (∫ u in (0 : ℝ)..t, r * (g u - 1)) + r ^ 2 * t := by
  rw [integral_const_mul, integral_const_mul,
    integral_sub (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_const, smul_eq_mul]
  ring

/-- The window average of the conditional excess, counting both orders. -/
theorem mandel_eq (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    mandel Γ Δ Ω T = 2 * (∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t) / T := by
  have hr := single_pos hΓ Δ hΩ
  have hc := correlation_continuous hΓ Δ hΩ
  have hs := surplus_continuous hΓ Δ hΩ
  unfold mandel factorialMoment
  simp_rw [pair_integral hc (single Γ Δ Ω)]
  have i : IntervalIntegrable (fun t => single Γ Δ Ω * surplus Γ Δ Ω t)
      MeasureTheory.volume 0 T := (continuous_const.mul hs).intervalIntegrable _ _
  have j : IntervalIntegrable (fun t : ℝ => single Γ Δ Ω ^ 2 * t)
      MeasureTheory.volume 0 T := (continuous_const.mul continuous_id').intervalIntegrable _ _
  unfold surplus at i ⊢
  rw [integral_add i j,
    integral_const_mul, integral_const_mul, integral_id]
  field_simp
  ring

private theorem decay_integral (hΓ : 0 < Γ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, exp (-(Γ * t) / 2) / 2) = (1 - exp (-(Γ * T) / 2)) / Γ := by
  have h (t : ℝ) : HasDerivAt (fun x => -exp (-(Γ * x) / 2) / Γ)
      (exp (-(Γ * t) / 2) / 2) t := by
    convert (((((hasDerivAt_id' t).const_mul Γ).neg.div_const 2).exp).neg.div_const Γ) using 1
    field_simp
    simp [neg_div]
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t => exp (-(Γ * t) / 2) / 2).intervalIntegrable _ _)]
  simp
  ring

/-- Finite-window guarantee with no restriction on the detuning. -/
theorem mandel_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    |mandel Γ Δ Ω T - longQ Γ Δ Ω| ≤ 2 * (1 - exp (-(Γ * T) / 2)) / (Γ * T) := by
  have hs := surplus_continuous hΓ Δ hΩ
  have hb : |∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t - excess Γ Δ Ω| ≤
      ∫ t in (0 : ℝ)..T, exp (-(Γ * t) / 2) / 2 :=
    (abs_integral_le_integral_abs hT.le).trans (integral_mono_on hT.le
      ((hs.sub continuous_const).abs.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => exp (-(Γ * t) / 2) / 2).intervalIntegrable _ _)
      fun _ ht => surplus_bound hΓ Δ hΩ ht.1)
  rw [decay_integral hΓ, integral_sub (hs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_const, smul_eq_mul, sub_zero] at hb
  rw [mandel_eq hΓ Δ hΩ hT, longQ,
    show 2 * (∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t) / T - 2 * excess Γ Δ Ω =
      2 / T * ((∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t) - T * excess Γ Δ Ω) by field_simp,
    abs_mul, abs_of_pos (show 0 < 2 / T by positivity)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / T)).trans_eq
  ring

/-- At long times the Mandel parameter is twice the integrated excess after reset. -/
theorem mandel_limit (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    Tendsto (mandel Γ Δ Ω) atTop (𝓝 (longQ Γ Δ Ω)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun T => 2 / (Γ * T)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hΓ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.dist_eq]
  exact (mandel_bound hΓ Δ hΩ hT).trans (div_le_div_of_nonneg_right
    (by linarith [exp_pos (-(Γ * T) / 2)]) (by positivity))

private theorem lower_gap (Γ Δ Ω : ℝ) :
    8 * Ω ^ 2 * (4 * Δ ^ 2 - 3 * Γ ^ 2) + 3 * width Γ Δ Ω ^ 2 =
    3 * (Γ ^ 2 - 2 * Ω ^ 2) ^ 2 +
      Δ ^ 2 * (24 * Γ ^ 2 + 80 * Ω ^ 2 + 48 * Δ ^ 2) := by
  unfold width
  ring

/-- Limiting noise lies above −3/4 and strictly below 1/4.
The bounds concern Q, with zero corresponding to Poisson variance. -/
theorem limit_range (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    -(3 / 4) ≤ longQ Γ Δ Ω ∧ longQ Γ Δ Ω < 1 / 4 := by
  have hd := width_pos hΓ Δ Ω
  unfold longQ excess
  constructor
  · field_simp
    linarith only [lower_gap Γ Δ Ω, sq_nonneg (Γ ^ 2 - 2 * Ω ^ 2),
      show 0 ≤ Δ ^ 2 * (24 * Γ ^ 2 + 80 * Ω ^ 2 + 48 * Δ ^ 2) by positivity]
  · field_simp
    unfold width
    linarith only [sq_nonneg (Γ ^ 2 + 4 * Δ ^ 2 - 2 * Ω ^ 2),
      mul_pos (sq_pos_of_pos hΓ) (sq_pos_of_ne_zero hΩ)]

/-- The least noise occurs at unit saturation on resonance. -/
theorem minimum_iff (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    longQ Γ Δ Ω = -(3 / 4) ↔ Δ = 0 ∧ 2 * Ω ^ 2 = Γ ^ 2 := by
  have hd := width_pos hΓ Δ Ω
  unfold longQ excess
  constructor
  · intro h
    field_simp at h
    have z : 3 * (Γ ^ 2 - 2 * Ω ^ 2) ^ 2 +
        Δ ^ 2 * (24 * Γ ^ 2 + 80 * Ω ^ 2 + 48 * Δ ^ 2) = 0 := by
      rw [← lower_gap]
      linarith only [h]
    obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z
    have h1 : 0 < 24 * Γ ^ 2 + 80 * Ω ^ 2 + 48 * Δ ^ 2 := by positivity
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_right h1.ne'),
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)))).symm⟩
  · rintro ⟨rfl, h⟩
    field_simp
    unfold width
    rw [← h]
    ring

/-- The sign changes at twice the absolute detuning equal to √3 Γ. -/
theorem positive_iff (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    0 < longQ Γ Δ Ω ↔ 3 * Γ ^ 2 < 4 * Δ ^ 2 := by
  have hd := width_pos hΓ Δ Ω
  rw [longQ, excess, mul_pos_iff_of_pos_left (by norm_num),
    div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hΩ), sub_pos]

end
end PhyslibQuantumOptics.Fluorescence
