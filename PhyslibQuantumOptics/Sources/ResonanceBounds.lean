/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibQuantumOptics.Sources.Resonance

/-!
# Bounds on the rise and decay of the fluorescence correlation

## Overview

A single envelope works at every drive strength, even across critical
damping. Write `g` for the normalised fluorescence curve, `T` for its
transient and `R = 1 − g − Γ T/2`. The quantity
`exp(Γ t) (R² + Ω² T²)` decreases. This controls `R`, then `T` by
integrating `T' + Γ T = R`. No estimate divides by the oscillation frequency.

## Key results

* `curve_envelope` gives `|1 − g(t)| ≤ 2 exp(−Γ t/2) − exp(−Γ t)`.
* `curve_tendsto_one` gives recovery at long delay.
* `curve_weak_limit` shows that the lower envelope is sharp.
* `curve_le_quadratic` gives a short-delay bound for a detector of finite resolution.

## Hypotheses

These are bounds on the resonant solution from a ground-state start, with
positive spontaneous decay rate and constant real drive, at nonnegative delay.
The interpretation as a normalised correlation requires nonzero count rate.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence

open Real Filter
open scoped Topology
noncomputable section

variable {Γ Ω t : ℝ}

private lemma le_initial {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (h : ∀ x, 0 ≤ x → d x ≤ 0) (ht : 0 ≤ t) : f t ≤ f 0 := by
  have hf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have ha : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      hf.continuous.continuousOn hf.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact h x (interior_subset hx)
  exact ha Set.self_mem_Ici ht ht

private def mode (Γ Ω t : ℝ) : ℝ := 1 - curve Γ Ω t - Γ / 2 * transient Γ Ω t

private lemma mode_deriv (Γ Ω t : ℝ) :
    HasDerivAt (mode Γ Ω) (-(Γ / 2) * mode Γ Ω t - Ω ^ 2 * transient Γ Ω t) t := by
  convert! ((curve_deriv Γ Ω t).const_sub 1).sub
    ((transient_deriv Γ Ω t).const_mul (Γ / 2)) using 1
  unfold mode
  ring

private lemma mode_bound (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
    |mode Γ Ω t| ≤ exp (-(Γ / 2 * t)) := by
  let V := fun x => exp (Γ * x) * (mode Γ Ω x ^ 2 + Ω ^ 2 * transient Γ Ω x ^ 2)
  have hd (x : ℝ) : HasDerivAt V
      (-(exp (Γ * x) * Γ * Ω ^ 2 * transient Γ Ω x ^ 2)) x := by
    convert! ((hasDerivAt_id' x).const_mul Γ).exp.mul
      (((mode_deriv Γ Ω x).fun_pow 2).add
        (((transient_deriv Γ Ω x).fun_pow 2).const_mul (Ω ^ 2))) using 1
    simp only [mode, Pi.add_apply, Nat.cast_ofNat]
    ring
  have hv : V t ≤ 1 := by
    refine (le_initial hd (fun x _ => neg_nonpos.mpr (by positivity)) ht).trans_eq ?_
    simp [V, mode]
  apply abs_le_of_sq_le_sq _ (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (Γ * t))
  rw [sq (exp _), ← exp_add, ← exp_add, show Γ * t + (-(Γ / 2 * t) + -(Γ / 2 * t)) = 0 by ring,
    exp_zero]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (exp_pos _).le) hv

private lemma signed_transient (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) (σ : ℝ)
    (hs : ∀ x, 0 ≤ x → σ * mode Γ Ω x ≤ |mode Γ Ω x|) :
    σ * (Γ / 2 * transient Γ Ω t) ≤ exp (-(Γ / 2 * t)) - exp (-(Γ * t)) := by
  let F := fun x => exp (Γ * x) * (σ * (Γ / 2 * transient Γ Ω x)) - exp (Γ / 2 * x)
  have hd (x : ℝ) : HasDerivAt F
      (Γ / 2 * (exp (Γ * x) * (σ * mode Γ Ω x) - exp (Γ / 2 * x))) x := by
    have he := ((hasDerivAt_id' x).const_mul Γ).exp
    have hu := ((transient_deriv Γ Ω x).const_mul (Γ / 2)).const_mul σ
    convert! (he.fun_mul hu).fun_sub ((hasDerivAt_id' x).const_mul (Γ / 2)).exp using 1
    unfold mode
    ring
  have hdec (x : ℝ) (hx : 0 ≤ x) :
      Γ / 2 * (exp (Γ * x) * (σ * mode Γ Ω x) - exp (Γ / 2 * x)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    refine (mul_le_mul_of_nonneg_left ((hs x hx).trans (mode_bound hΓ Ω hx))
      (exp_pos (Γ * x)).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have h := le_initial hd hdec ht
  apply le_of_mul_le_mul_left _ (exp_pos (Γ * t))
  rw [mul_sub, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
    show Γ * t + -(Γ / 2 * t) = Γ / 2 * t by ring]
  simp only [F, transient_zero, mul_zero, exp_zero] at h
  linarith

private lemma transient_bound (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
    |Γ / 2 * transient Γ Ω t| ≤ exp (-(Γ / 2 * t)) - exp (-(Γ * t)) := by
  apply abs_le.mpr
  constructor
  · have h := signed_transient hΓ Ω ht (-1) (by
      intro x _
      simpa using neg_le_abs (mode Γ Ω x))
    linarith
  · simpa using signed_transient hΓ Ω ht 1 (by
      intro x _
      simpa using le_abs_self (mode Γ Ω x))

/-- One envelope for every drive strength. It also bounds the overshoot. -/
theorem curve_envelope (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
    |1 - curve Γ Ω t| ≤ 2 * exp (-(Γ / 2 * t)) - exp (-(Γ * t)) := by
  calc
    _ = |mode Γ Ω t + Γ / 2 * transient Γ Ω t| := by rw [mode, sub_add_cancel]
    _ ≤ |mode Γ Ω t| + |Γ / 2 * transient Γ Ω t| := abs_add_le _ _
    _ ≤ _ := by linarith [mode_bound hΓ Ω ht, transient_bound hΓ Ω ht]

/-- At long delay the fluorescence correlation tends to one. -/
theorem curve_tendsto_one (hΓ : 0 < Γ) (Ω : ℝ) :
    Tendsto (curve Γ Ω) atTop (𝓝 1) := by
  have decay (a : ℝ) (ha : 0 < a) :
      Tendsto (fun t => exp (-(a * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := ((decay (Γ / 2) (by positivity)).const_mul 2).sub (decay Γ hΓ)
  simp only [mul_zero, sub_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_eq_abs, abs_sub_comm]
  exact curve_envelope hΓ Ω ht

/-- The recovery is at least as large as in the weak-drive limit. -/
theorem curve_lower (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
    (1 - exp (-(Γ / 2 * t))) ^ 2 ≤ curve Γ Ω t := by
  have h := (abs_le.mp (curve_envelope hΓ Ω ht)).2
  rw [show exp (-(Γ * t)) = exp (-(Γ / 2 * t)) ^ 2 by
    rw [sq, ← exp_add]
    congr 1
    ring] at h
  linarith

/-- A nonzero delay gives a strictly positive normalised pair density. -/
theorem curve_pos (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 < t) : 0 < curve Γ Ω t := by
  have he : exp (-(Γ / 2 * t)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  exact (sq_pos_of_pos (sub_pos.mpr he)).trans_le (curve_lower hΓ Ω ht.le)

/-- The short-delay quadratic bound, valid even if the observation window
extends beyond the first oscillation. -/
theorem curve_le_quadratic (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
    curve Γ Ω t ≤ (Γ ^ 2 + 2 * Ω ^ 2) * t ^ 2 / 4 := by
  have hu (x : ℝ) (hx : 0 ≤ x) : transient Γ Ω x ≤ x := by
    let a := Γ / 2 * x
    have ha : 0 ≤ a := by unfold a; positivity
    have h := (abs_le.mp (transient_bound hΓ Ω hx)).2
    apply le_of_mul_le_mul_left _ (show 0 < Γ / 2 by positivity)
    refine h.trans ?_
    calc
      _ = exp (-a) * (1 - exp (-a)) := by
        rw [mul_sub, mul_one, ← exp_add, show -a + -a = -(Γ * x) by unfold a; ring]
      _ ≤ exp (-a) * a :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-a)]) (exp_pos _).le
      _ ≤ a := mul_le_of_le_one_left ha (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  let V := fun x => curve Γ Ω x - (Γ ^ 2 + 2 * Ω ^ 2) * x ^ 2 / 4
  have hd (x : ℝ) : HasDerivAt V
      ((Ω ^ 2 + Γ ^ 2 / 2) * (transient Γ Ω x - x)) x := by
    convert! (curve_deriv Γ Ω x).fun_sub
      ((((hasDerivAt_id' x).fun_pow 2).const_mul (Γ ^ 2 + 2 * Ω ^ 2)).div_const 4) using 1
    simp only [Nat.cast_ofNat]
    ring
  have h := le_initial hd (fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hu x hx))) ht
  simpa [V] using h

/-- The lower bound is sharp in the weak-drive limit. At zero drive itself
the emitter is dark and there is no normalised measurement. -/
theorem curve_weak_limit (hΓ : 0 < Γ) (t : ℝ) :
    Tendsto (fun Ω => curve Γ Ω t) (𝓝 0) (𝓝 ((1 - exp (-(Γ / 2 * t))) ^ 2)) := by
  let a := fun Ω => Ω ^ 2 - Γ ^ 2 / 16
  have ha : a 0 < 0 := by
    simp only [a, zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact neg_lt_zero.mpr (by positivity)
  let w := fun Ω => √(-a Ω)
  have hw : w 0 = Γ / 4 := by
    simp only [w]
    rw [sqrt_eq_iff_eq_sq (neg_pos.mpr ha).le (by positivity)]
    unfold a
    ring
  let F := fun Ω => 1 - exp (-(3 * Γ / 4) * t) *
    (cosh (w Ω * t) + 3 * Γ / 4 * (sinh (w Ω * t) / w Ω))
  have hc : ContinuousAt F 0 := by
    have hw0 : w 0 ≠ 0 := by rw [hw]; positivity
    have hwc : ContinuousAt w 0 := by unfold w a; fun_prop
    unfold F
    fun_prop
  have he : F =ᶠ[𝓝 0] (fun Ω => curve Γ Ω t) := by
    have hac : ContinuousAt a 0 := by unfold a; fun_prop
    filter_upwards [hac.eventually_lt continuousAt_const ha] with Ω hΩ
    change a Ω < 0 at hΩ
    simp only [F, w, curve, sine, cosine, show Ω ^ 2 - Γ ^ 2 / 16 = a Ω by rfl,
      ite_eq_right hΩ.not_gt, ite_eq_right hΩ.ne]
  have h := hc.tendsto.congr' he
  suffices eq : F 0 = (1 - exp (-(Γ / 2 * t))) ^ 2 by rwa [eq] at h
  simp only [F, hw, cosh_eq, sinh_eq]
  have hplus : exp (-(3 * Γ / 4) * t) * exp (Γ / 4 * t) = exp (-(Γ / 2 * t)) := by
    rw [← exp_add]
    congr 1
    ring
  have hminus : exp (-(3 * Γ / 4) * t) * exp (-(Γ / 4 * t)) = exp (-(Γ / 2 * t)) ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  field_simp
  ring_nf at hplus hminus ⊢
  linarith only [hplus, hminus]

end
end PhyslibQuantumOptics.Fluorescence
