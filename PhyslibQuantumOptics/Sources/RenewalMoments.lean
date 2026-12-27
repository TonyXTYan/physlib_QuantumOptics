/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhyslibQuantumOptics.Sources.Renewal

/-!
# Factorial moments from a renewal equation

## Overview

The first photon in an interval has a different waiting-time law from
the next ones if the emitter starts in its stationary state. Split the
mean emission density at that first jump. Integrating once gives the
mean count. Convolving the density with twice the mean after reset
gives the second factorial moment.

## Key results

* `conv_assoc` puts the two orders of integration over the time-ordered
  triangle in correspondence.
* `moment_step` shows that the integrals of the emission densities solve
  the recursion for the first two count moments.

## Hypotheses

The emission and first-arrival densities are continuous and obey a
renewal equation on nonnegative times. The post-jump state is fixed.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence.Renewal

open MeasureTheory Set intervalIntegral
noncomputable section

private theorem triangle {T : ℝ} (hT : 0 ≤ T) (F : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry F)) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..x, F x y) =
      ∫ y in (0 : ℝ)..T, ∫ x in y..T, F x y := by
  let G (x y : ℝ) := (Iic x).indicator (F x) y
  have hG : Integrable (Function.uncurry G)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
    rw [Measure.prod_restrict]
    have hc : IsCompact (Icc 0 T ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
    exact (hf.continuousOn.integrableOn_compact (μ := volume.prod volume) hc).indicator
      (measurableSet_le (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)) measurable_fst)
  rw [integral_of_le hT, integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap hG).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have e : Icc 0 T ∩ Iic x = Icc 0 x := by
      ext y
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
    dsimp only
    rw [integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
    simp only [G, setIntegral_indicator measurableSet_Iic, e]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have e : Icc 0 T ∩ Ici y = Icc y T := by
      ext x
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hy.1.trans h.1, h.2⟩, h.1⟩⟩
    have gg : (fun x => G x y) = (Ici y).indicator (fun x => F x y) := by
      ext x
      simp [G, indicator]
    dsimp only
    rw [integral_of_le hy.2, ← integral_Icc_eq_integral_Ioc, gg,
      setIntegral_indicator measurableSet_Ici, e]

variable {f g h : ℝ → ℝ} {T : ℝ}

/-- Causal convolution is associative on nonnegative times. -/
theorem conv_assoc (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hT : 0 ≤ T) :
    conv (conv f g) h T = conv f (conv g h) T := by
  have eq := triangle hT (fun x y => f y * g (x-y) * h (T-x)) (by
    unfold Function.uncurry
    fun_prop)
  unfold conv
  simp_rw [intervalIntegral.integral_mul_const] at eq
  rw [eq]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  have e := intervalIntegral.integral_comp_sub_right (a := y) (b := T)
    (fun u => g u * h (T-y-u)) y
  simp only [sub_self, show ∀ x : ℝ, T-y-(x-y) = T-x by intro; ring] at e
  rw [← e]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

/-- Apply any continuous reward h to the renewal equation for the
event density g₀. The first event contributes h and starts a new
copy with density g. This gives both moment recursions, by taking h
equal to one and to twice the mean count following a reset. -/
theorem moment_step {g₀ : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (he : ∀ t, 0 ≤ t → g₀ t = f t + conv f g t) (hT : 0 ≤ T) :
    conv g₀ h T = conv f (fun u => h u + conv g h u) T := by
  have hfg := continuous_conv hf hg
  have hgh := continuous_conv hg hh
  calc
    _ = ∫ t in (0 : ℝ)..T, (f t + conv f g t) * h (T - t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      simp only [he _ ht.1]
    _ = conv f h T + conv (conv f g) h T := by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add
        ((show Continuous (fun t => f t * h (T-t)) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t => conv f g t * h (T-t)) by fun_prop).intervalIntegrable _ _)
    _ = _ := by
      rw [conv_assoc hf hg hh hT]
      unfold conv
      simp_rw [mul_add]
      exact (intervalIntegral.integral_add
        ((show Continuous (fun t => f t * h (T-t)) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t => f t * conv g h (T-t)) by fun_prop).intervalIntegrable _ _)).symm

end
end PhyslibQuantumOptics.Fluorescence.Renewal
