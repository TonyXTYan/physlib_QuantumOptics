/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountWindows

/-!
# First finite-time correction to the Mandel parameter

## Overview

Integrate the departure of the conditional count surplus from its
long-time value. A second linear functional on the Bloch vector gives
this integral exactly from the endpoint of the ground-state recovery.
Its stationary value A determines the correction 2A/T to the Mandel
parameter. The remaining error is exponentially small.

## Key results

* `countCorrection` gives A in terms of the linewidth, detuning and drive.
* `integrated_surplus_bound` bounds the error in the integrated surplus
  by exp(−ΓT/2)/Γ, uniformly in detuning and Rabi frequency.
* `mandel_correction_bound` bounds the finite-window parameter about
  Q∞ + 2A/T for every positive duration.
* `mandel_correction_limit` identifies the coefficient of 1/T.

## Hypotheses

Use the stationary ideal counting moments of `CountWindows` for one
two-level emitter, with constant nonzero drive, arbitrary detuning,
positive population decay rate Γ and no additional dephasing.
-/

namespace PhyslibQuantumOptics.Fluorescence
open PhyslibQuantumMechanics.AtomicPhysics Real Filter Topology
open intervalIntegral
noncomputable section

/-- Half the coefficient of 1/T in the Mandel parameter. This quantity
has units of time and can have either sign. -/
def countCorrection (Γ Δ Ω : ℝ) : ℝ :=
  Ω ^ 2 * ((3 * Γ ^ 2 - 4 * Δ ^ 2) ^ 2 - 2 * (Γ ^ 2 + 4 * Δ ^ 2) * width Γ Δ Ω) /
    (Γ * width Γ Δ Ω ^ 3)

variable {Γ Δ Ω T : ℝ}

private def coeffY (Γ Δ Ω : ℝ) := Ω * (3 * Γ ^ 2 - 4 * Δ ^ 2) / width Γ Δ Ω ^ 2

private def coeffX (Γ Δ Ω : ℝ) :=
  -2 * Δ * (coeffY Γ Δ Ω + 2 * Ω / width Γ Δ Ω) / Γ

private def coeffP (Γ Δ Ω : ℝ) :=
  ((Γ ^ 2 + 4 * Δ ^ 2) / width Γ Δ Ω - 2 * Ω * coeffY Γ Δ Ω) / Γ

/-- A primitive of the offset relative to its stationary value. -/
private def primitive (Γ Δ Ω x y p : ℝ) :=
  coeffX Γ Δ Ω * x + coeffY Γ Δ Ω * y + coeffP Γ Δ Ω * p

private theorem primitive_deriv {x y p : ℝ → ℝ} (h : Bloch Γ Δ Ω x y p)
    (hΓ : 0 < Γ) (t : ℝ) :
    HasDerivAt (fun u => primitive Γ Δ Ω (x u) (y u) (p u))
      (offset Γ Δ Ω (x t) (y t) (p t) - excess Γ Δ Ω) t := by
  have hd := width_pos hΓ Δ Ω
  apply ((((h.dx t).const_mul (coeffX Γ Δ Ω)).add
    ((h.dy t).const_mul (coeffY Γ Δ Ω))).add ((h.dp t).const_mul (coeffP Γ Δ Ω))).congr_deriv
  unfold coeffX coeffP coeffY offset excess
  field_simp
  unfold width
  ring

private theorem primitive_stationary (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    primitive Γ Δ Ω (inPhase Γ Δ Ω) (quadrature Γ Δ Ω) (excitation Γ Δ Ω) =
      countCorrection Γ Δ Ω := by
  have hd := width_pos hΓ Δ Ω
  unfold primitive coeffX coeffP coeffY inPhase quadrature excitation countCorrection
  field_simp
  unfold width
  ring

private def endpoint (Γ Δ Ω t : ℝ) :=
  primitive Γ Δ Ω (xCoord (recovery Γ Δ Ω t)) (yCoord (recovery Γ Δ Ω t))
    (population (recovery Γ Δ Ω t))

private theorem endpoint_zero (Γ Δ Ω : ℝ) : endpoint Γ Δ Ω 0 = 0 := by
  simp [endpoint, primitive, xCoord, yCoord, population, recovery, ground]

private theorem endpoint_limit (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    Tendsto (endpoint Γ Δ Ω) atTop (𝓝 (countCorrection Γ Δ Ω)) := by
  obtain ⟨hx, hy, hp⟩ := (recovery_bloch hΓ Δ Ω).relaxes hΓ
  rw [← primitive_stationary hΓ]
  exact ((hx.const_mul _).add (hy.const_mul _)).add (hp.const_mul _)

private theorem integrated_surplus (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (a b : ℝ) :
    (∫ t in a..b, surplus Γ Δ Ω t - excess Γ Δ Ω) =
      endpoint Γ Δ Ω b - endpoint Γ Δ Ω a := by
  have h := recovery_bloch hΓ Δ Ω
  refine integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
    (((surplus_continuous hΓ Δ hΩ).sub continuous_const).intervalIntegrable _ _)
  rw [surplus_eq hΓ Δ hΩ, h.integrated_excess hΓ]
  have hz : offset Γ Δ Ω (xCoord (recovery Γ Δ Ω 0)) (yCoord (recovery Γ Δ Ω 0))
      (population (recovery Γ Δ Ω 0)) = 0 := by
    simp [offset, xCoord, yCoord, population, recovery, ground]
  rw [hz, sub_zero]
  exact primitive_deriv h hΓ t

private theorem decay_tail (hΓ : 0 < Γ) (T U : ℝ) :
    (∫ t in T..U, exp (-(Γ * t) / 2) / 2) ≤ exp (-(Γ * T) / 2) / Γ := by
  have h (t : ℝ) : HasDerivAt (fun u => -exp (-(Γ * u) / 2) / Γ)
      (exp (-(Γ * t) / 2) / 2) t := by
    apply (((((hasDerivAt_id' t).const_mul Γ).neg.div_const 2).exp).neg.div_const Γ).congr_deriv
    field_simp
    simp [neg_div]
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t => exp (-(Γ * t) / 2) / 2).intervalIntegrable _ _)]
  rw [neg_div Γ, neg_div Γ]
  linarith only [show 0 < exp (-(Γ * U) / 2) / Γ by positivity]

/-- The departure of the integrated surplus from its asymptotic straight line.
The bound is uniform in the detuning and drive. -/
theorem integrated_surplus_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 ≤ T) :
    |(∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t - excess Γ Δ Ω) - countCorrection Γ Δ Ω| ≤
      exp (-(Γ * T) / 2) / Γ := by
  rw [integrated_surplus hΓ Δ hΩ, endpoint_zero, sub_zero, abs_sub_comm]
  apply le_of_tendsto ((endpoint_limit hΓ Δ Ω).sub_const (endpoint Γ Δ Ω T)).abs
  filter_upwards [eventually_ge_atTop T] with U hU
  change |endpoint Γ Δ Ω U - endpoint Γ Δ Ω T| ≤ _
  rw [← integrated_surplus hΓ Δ hΩ]
  have hs := surplus_continuous hΓ Δ hΩ
  exact (abs_integral_le_integral_abs hU).trans <| (integral_mono_on hU
    ((hs.sub continuous_const).abs.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => exp (-(Γ * t) / 2) / 2).intervalIntegrable _ _)
    (fun _ ht => surplus_bound hΓ Δ hΩ (hT.trans ht.1))).trans (decay_tail hΓ T U)

private theorem scaled_mandel (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    T * (mandel Γ Δ Ω T - longQ Γ Δ Ω) =
      2 * ∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t - excess Γ Δ Ω := by
  rw [mandel_eq hΓ Δ hΩ hT, longQ, integral_sub
    ((surplus_continuous hΓ Δ hΩ).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_const, smul_eq_mul]
  field_simp
  ring

/-- Adding the explicit 1/T correction leaves an exponentially small error. -/
theorem mandel_correction_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    |mandel Γ Δ Ω T - (longQ Γ Δ Ω + 2 * countCorrection Γ Δ Ω / T)| ≤
      2 * exp (-(Γ * T) / 2) / (Γ * T) := by
  have e : mandel Γ Δ Ω T - (longQ Γ Δ Ω + 2 * countCorrection Γ Δ Ω / T) =
      2 / T * ((∫ t in (0 : ℝ)..T, surplus Γ Δ Ω t - excess Γ Δ Ω) - countCorrection Γ Δ Ω) := by
    field_simp
    linarith only [scaled_mandel hΓ Δ hΩ hT]
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 / T)]
  apply (mul_le_mul_of_nonneg_left (integrated_surplus_bound hΓ Δ hΩ hT.le)
    (by positivity : 0 ≤ 2 / T)).trans_eq
  ring

/-- Twice `countCorrection` is the exact coefficient of 1/T. -/
theorem mandel_correction_limit (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    Tendsto (fun T => T * (mandel Γ Δ Ω T - longQ Γ Δ Ω)) atTop
      (𝓝 (2 * countCorrection Γ Δ Ω)) := by
  refine ((endpoint_limit hΓ Δ Ω).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [scaled_mandel hΓ Δ hΩ hT, integrated_surplus hΓ Δ hΩ, endpoint_zero, sub_zero]

end
end PhyslibQuantumOptics.Fluorescence
