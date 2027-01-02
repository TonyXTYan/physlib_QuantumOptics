/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.WindowMemory
import PhyslibQuantumOptics.Sources.CountCorrection

/-!
# How a gap erases the memory of fluorescence counts

## Overview

The deviation of the one-window variance from a straight line decays
exponentially. In a mixed finite difference across a positive gap the
whole line cancels. For adjacent windows its intercept survives, so
the covariance need not go to zero even for very long records. The
corresponding *correlation coefficient* also involves both variances.

## Key results

* `gap_bound` bounds the covariance uniformly in both window lengths.
* `adjacent_bound` controls the approach to the limiting covariance
  −R A. Here R is the stationary rate and A is half the coefficient
  of 1/T in the finite-window Mandel parameter.
* `opposite_signs` gives two sources with identical brightness and
  opposite signs of covariance for adjacent windows that are both
  at least ten lifetimes long.

## Hypotheses

Use stationary two-level emission at a fixed nonzero drive and positive
linewidth. Durations and the unobserved gap are nonnegative. The two
examples use linewidth units and ideal registration.
-/

namespace PhyslibQuantumOptics.Fluorescence.Ideal

open PhyslibQuantumMechanics.AtomicPhysics Real
open intervalIntegral
noncomputable section

variable {Γ Δ Ω t g s T : ℝ}

private def residual (Γ Δ Ω t : ℝ) : ℝ :=
  variance Γ Δ Ω t - single Γ Δ Ω *
    ((1 + longQ Γ Δ Ω) * t + 2 * countCorrection Γ Δ Ω)

private theorem residual_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (hT : 0 ≤ T) (ht : T ≤ t) :
    |residual Γ Δ Ω t| ≤ 2 * single Γ Δ Ω * (exp (-(Γ*T)/2) / Γ) := by
  have ht0 := hT.trans ht
  have he : residual Γ Δ Ω t = 2 * single Γ Δ Ω *
      ((∫ u in (0 : ℝ)..t, surplus Γ Δ Ω u - excess Γ Δ Ω) - countCorrection Γ Δ Ω) := by
    rcases ht0.eq_or_lt with h0|hp
    · subst t
      simp [residual, variance]
      ring
    · rw [residual, variance, mandel_eq hΓ Δ hΩ hp, longQ, integral_sub
        ((surplus_continuous hΓ Δ hΩ).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_const, smul_eq_mul]
      field_simp
      ring
  have hr := single_pos hΓ Δ hΩ
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * single Γ Δ Ω)]
  refine mul_le_mul_of_nonneg_left ((integrated_surplus_bound hΓ Δ hΩ ht0).trans ?_)
    (by positivity)
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht hΓ.le])) hΓ.le

/-- Uniform decay across a gap, regardless of the lengths on either side. -/
theorem gap_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    |memory Γ Δ Ω t g s| ≤ 4 * single Γ Δ Ω / Γ * exp (-(Γ*g)/2) := by
  have he : 2 * memory Γ Δ Ω t g s = residual Γ Δ Ω (t+g+s) - residual Γ Δ Ω (t+g)
      - residual Γ Δ Ω (g+s) + residual Γ Δ Ω g := by
    rw [separated_covariance hΓ Δ hΩ ht hg hs]
    unfold residual
    ring
  rw [show 4 * single Γ Δ Ω / Γ * exp (-(Γ*g)/2) =
    4 * single Γ Δ Ω * (exp (-(Γ*g)/2) / Γ) by ring]
  have hb (x : ℝ) (hx : g ≤ x) := abs_le.mp (residual_bound hΓ Δ hΩ hg hx)
  apply abs_le.mpr
  constructor <;> linarith only [he, hb (t+g+s) (by linarith), hb (t+g) (by linarith),
    hb (g+s) (by linarith), hb g le_rfl]

/-- For adjacent windows both at least T long, the constant term in the
one-window variance leaves a covariance of −R A up to this explicit error. -/
theorem adjacent_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (hT : 0 ≤ T) (ht : T ≤ t) (hs : T ≤ s) :
    |memory Γ Δ Ω t 0 s + single Γ Δ Ω * countCorrection Γ Δ Ω| ≤
      3 * single Γ Δ Ω / Γ * exp (-(Γ*T)/2) := by
  have he : 2 * (memory Γ Δ Ω t 0 s + single Γ Δ Ω * countCorrection Γ Δ Ω) =
      residual Γ Δ Ω (t+s) - residual Γ Δ Ω t - residual Γ Δ Ω s := by
    rw [adjacent_covariance hΓ Δ hΩ (hT.trans ht) (hT.trans hs)]
    unfold residual
    ring
  rw [show 3 * single Γ Δ Ω / Γ * exp (-(Γ*T)/2) =
    3 * single Γ Δ Ω * (exp (-(Γ*T)/2) / Γ) by ring]
  have hb (x : ℝ) (hx : T ≤ x) := abs_le.mp (residual_bound hΓ Δ hΩ hT hx)
  apply abs_le.mpr
  constructor <;> linarith only [he, hb (t+s) (by linarith), hb t ht, hb s hs]

/-- Two sources with the same mean rate 1/4 and perfect zero-delay
antibunching have *opposite* signs of adjacent count covariance. -/
theorem opposite_signs (ht : 10 ≤ t) (hs : 10 ≤ s) :
    single 1 0 (Real.sqrt (1/2)) = 1/4 ∧ single 1 (-1/2) 1 = 1/4 ∧
    correlation 1 0 (Real.sqrt (1/2)) 0 = 0 ∧ correlation 1 (-1/2) 1 0 = 0 ∧
    memory 1 0 (Real.sqrt (1/2)) t 0 s < 0 ∧ 0 < memory 1 (-1/2) 1 t 0 s := by
  have h : (0:ℝ) < 1 := zero_lt_one
  have hw : Real.sqrt (1/2) ≠ 0 := by positivity
  have hw2 : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have r₁ : single 1 0 (Real.sqrt (1/2)) = 1/4 := by
    norm_num [single_eq, scattering, excitation, width, hw2]
  have r₂ : single 1 (-1/2) 1 = 1/4 := by
    norm_num [single_eq, scattering, excitation, width]
  have a₁ : countCorrection 1 0 (Real.sqrt (1/2)) = 5/16 := by
    norm_num [countCorrection, width, hw2]
  have a₂ : countCorrection 1 (-1/2) 1 = -3/16 := by
    norm_num [countCorrection, width]
  have he : exp (-(1*10)/2) ≤ 1/32 := by
    have h₅ : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    rw [show (-(1*10)/2 : ℝ) = -5 by norm_num, exp_neg, h₅]
    have hm : (2:ℝ)^5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    linarith
  have h₁ := (abs_le.mp (adjacent_bound h 0 hw (by norm_num) ht hs)).2
  have h₂ := (abs_le.mp (adjacent_bound h (-1/2) h.ne' (by norm_num) ht hs)).1
  rw [r₁, a₁] at h₁
  rw [r₂, a₂] at h₂
  exact ⟨r₁, r₂, correlation_zero h _ hw, correlation_zero h _ h.ne',
    by linarith only [h₁, he], by linarith only [h₂, he]⟩

end
end PhyslibQuantumOptics.Fluorescence.Ideal
