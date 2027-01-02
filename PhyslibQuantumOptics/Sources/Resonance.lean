/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The return of a two-level atom to its steady population

## Overview

An emitted photon leaves the atom in the ground state. Under a resonant drive the
excited population starts with zero slope. It rises monotonically at weak drive
and overshoots its steady value at strong drive. The dividing line occurs
when the magnitude of the Rabi frequency is a quarter of the linewidth.

The optical Bloch equations couple the population `p` to a real coherence `y`.
Solving them together also fixes the normalisation of the fluorescence
correlation. The two elementary functions below describe the motion after
factoring out the decay at rate `3Γ/4`. They stay well defined at critical damping.

## Key results

* `resonant_solution` and `Resonant.unique` give existence and uniqueness.
* `Resonant.population` gives the steady population times `curve`.
* `curve_monotone` covers weak and critical drive.
* `curve_half_cycle` evaluates the overshoot at strong drive.

## Hypotheses

Use the two-level optical Bloch equations on resonance, with constant real Rabi
frequency Ω, positive spontaneous decay rate Γ and no other dephasing. Here
`ρ_ge = (x + i y) / 2` in ground, excited order. The equations on the full real
line select a smooth continuation through time zero. Only nonnegative delays
are physical. The construction allows a drive of zero, but normalising the
photon counts requires nonzero drive.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence

open Real Filter
open scoped Topology
noncomputable section

/-- The two resonant Bloch equations after a reset to the ground state. -/
def Resonant (Γ Ω : ℝ) (p y : ℝ → ℝ) : Prop :=
  p 0 = 0 ∧ y 0 = 0 ∧
    (∀ t, HasDerivAt p (Ω * y t / 2 - Γ * p t) t) ∧
    ∀ t, HasDerivAt y (Ω * (1 - 2 * p t) - Γ * y t / 2) t

/-- Oscillation with initial value one and zero initial slope for squared frequency `s`. -/
def cosine (s t : ℝ) : ℝ :=
  if 0 < s then cos (√s * t)
  else if s = 0 then 1 else cosh (√(-s) * t)

/-- Oscillation with initial value zero and unit initial slope for squared frequency `s`. -/
def sine (s t : ℝ) : ℝ :=
  if 0 < s then sin (√s * t) / √s
  else if s = 0 then t else sinh (√(-s) * t) / √(-s)

/-- Excited population as a fraction of its steady value for nonzero drive,
extended to zero drive by the weak-drive formula. -/
def curve (Γ Ω t : ℝ) : ℝ :=
  1 - exp (-(3 * Γ / 4) * t) *
    (cosine (Ω ^ 2 - Γ ^ 2 / 16) t + 3 * Γ / 4 * sine (Ω ^ 2 - Γ ^ 2 / 16) t)

/-- The transient in the coherence. Its product with `Ω² + Γ²/2` is the slope of `curve`. -/
def transient (Γ Ω t : ℝ) : ℝ :=
  exp (-(3 * Γ / 4) * t) * sine (Ω ^ 2 - Γ ^ 2 / 16) t

private lemma cosine_deriv (s t : ℝ) : HasDerivAt (cosine s) (-s * sine s t) t := by
  unfold cosine sine
  rcases lt_trichotomy 0 s with hs | hs | hs
  · simp only [ite_eq_left hs]
    convert ((hasDerivAt_id' t).const_mul (√s)).cos using 1
    have hp : 0 < √s := sqrt_pos.2 hs
    field_simp
    ring_nf
    rw [sq_sqrt hs.le]
  · subst s
    simpa using (hasDerivAt_const t (1 : ℝ))
  · simp only [ite_eq_right hs.not_gt, ite_eq_right hs.ne]
    convert ((hasDerivAt_id' t).const_mul (√(-s))).cosh using 1
    have hp : 0 < √(-s) := sqrt_pos.2 (neg_pos.2 hs)
    field_simp
    ring_nf
    rw [sq_sqrt (neg_pos.2 hs).le]
    ring

private lemma sine_deriv (s t : ℝ) : HasDerivAt (sine s) (cosine s t) t := by
  unfold cosine sine
  rcases lt_trichotomy 0 s with hs | hs | hs
  · simp only [ite_eq_left hs]
    convert (((hasDerivAt_id' t).const_mul (√s)).sin.div_const (√s)) using 1
    have hp : 0 < √s := sqrt_pos.2 hs
    field_simp
  · subst s
    simpa using hasDerivAt_id' t
  · simp only [ite_eq_right hs.not_gt, ite_eq_right hs.ne]
    convert (((hasDerivAt_id' t).const_mul (√(-s))).sinh.div_const (√(-s))) using 1
    have hp : 0 < √(-s) := sqrt_pos.2 (neg_pos.2 hs)
    field_simp

variable {Γ Ω t : ℝ}

/-- The ground-state start gives zero normalised intensity at zero delay. -/
@[simp] lemma curve_zero (Γ Ω : ℝ) : curve Γ Ω 0 = 0 := by
  simp [curve, cosine, sine]

/-- The transient starts at zero. -/
@[simp] lemma transient_zero (Γ Ω : ℝ) : transient Γ Ω 0 = 0 := by
  simp [transient, sine]

/-- The initial slope vanishes at every drive strength. -/
lemma curve_deriv (Γ Ω t : ℝ) :
    HasDerivAt (curve Γ Ω) ((Ω ^ 2 + Γ ^ 2 / 2) * transient Γ Ω t) t := by
  let s := Ω ^ 2 - Γ ^ 2 / 16
  have he := ((hasDerivAt_id' t).const_mul (-(3 * Γ / 4))).exp
  have ht := he.mul ((cosine_deriv s t).add ((sine_deriv s t).const_mul (3 * Γ / 4)))
  convert! ht.const_sub 1 using 1
  unfold transient s
  simp only [Pi.add_apply]
  ring

/-- The transient and the curve satisfy a first-order pair of equations. -/
lemma transient_deriv (Γ Ω t : ℝ) :
    HasDerivAt (transient Γ Ω) (1 - curve Γ Ω t - 3 * Γ / 2 * transient Γ Ω t) t := by
  have he := ((hasDerivAt_id' t).const_mul (-(3 * Γ / 4))).exp
  convert! he.mul (sine_deriv (Ω ^ 2 - Γ ^ 2 / 16) t) using 1
  unfold curve transient
  ring

/-- The population and coherence after photon emission solve both Bloch equations. -/
theorem resonant_solution (hΓ : 0 < Γ) (Ω : ℝ) :
    Resonant Γ Ω
      (fun t => Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) * curve Γ Ω t)
      (fun t => Ω * transient Γ Ω t + 2 * Γ * Ω / (Γ ^ 2 + 2 * Ω ^ 2) * curve Γ Ω t) := by
  have hd : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  refine ⟨by simp, by simp, fun t => ?_, fun t => ?_⟩
  · convert (curve_deriv Γ Ω t).const_mul (Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) using 1
    field_simp
    ring
  · convert ((transient_deriv Γ Ω t).const_mul Ω).add
      ((curve_deriv Γ Ω t).const_mul (2 * Γ * Ω / (Γ ^ 2 + 2 * Ω ^ 2))) using 1
    field_simp
    ring

variable {p y q z : ℝ → ℝ}

/-- Both the population and the coherence are fixed by the initial data.
The square distance of two solutions decreases forward in time and grows
at most exponentially backwards. -/
theorem Resonant.unique (h : Resonant Γ Ω p y) (k : Resonant Γ Ω q z) (hΓ : 0 < Γ) :
    p = q ∧ y = z := by
  let P := fun t => p t - q t
  let Y := fun t => y t - z t
  let V := fun t => 4 * P t ^ 2 + Y t ^ 2
  have h0 : V 0 = 0 := by simp [V, P, Y, h.1, h.2.1, k.1, k.2.1]
  have hd (t : ℝ) : HasDerivAt V (-(8 * Γ * P t ^ 2 + Γ * Y t ^ 2)) t := by
    have hp := ((h.2.2.1 t).sub (k.2.2.1 t)).pow 2
    have hy := ((h.2.2.2 t).sub (k.2.2.2 t)).pow 2
    convert! (hp.const_mul 4).add hy using 1
    simp only [P, Y, Pi.sub_apply, Nat.cast_ofNat]
    ring
  have hf : Antitone V := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact neg_nonpos.mpr (by positivity)
  have hb : Monotone (fun t => exp (2 * Γ * t) * V t) := by
    have aux (t : ℝ) : HasDerivAt (fun t => exp (2 * Γ * t) * V t)
        (exp (2 * Γ * t) * Γ * Y t ^ 2) t := by
      convert! ((hasDerivAt_id' t).const_mul (2 * Γ)).exp.mul (hd t) using 1
      unfold V
      ring
    apply monotone_of_deriv_nonneg (fun t => (aux t).differentiableAt)
    intro t
    rw [(aux t).deriv]
    positivity
  have hv (t : ℝ) : V t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · exact (hf ht).trans_eq h0
    · have hbound := hb ht
      simp only [h0, mul_zero] at hbound
      exact nonpos_of_mul_nonpos_right hbound (exp_pos _)
  constructor
  · funext t
    have hpt : P t = 0 := by nlinarith [show 4 * P t ^ 2 + Y t ^ 2 ≤ 0 from hv t, sq_nonneg (Y t)]
    exact sub_eq_zero.mp hpt
  · funext t
    have hyt : Y t = 0 := by nlinarith [show 4 * P t ^ 2 + Y t ^ 2 ≤ 0 from hv t, sq_nonneg (P t)]
    exact sub_eq_zero.mp hyt

/-- Excited population at delay `t`, including weak, critical and strong drive. -/
theorem Resonant.population (h : Resonant Γ Ω p y) (hΓ : 0 < Γ) (t : ℝ) :
    p t = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) * curve Γ Ω t :=
  congrFun (h.unique (resonant_solution hΓ Ω) hΓ).1 t

/-- Weak and critical drive give a monotone return to the steady population. -/
theorem curve_monotone (hΩ : Ω ^ 2 ≤ Γ ^ 2 / 16) :
    MonotoneOn (curve Γ Ω) (Set.Ici 0) := by
  have hd : Differentiable ℝ (curve Γ Ω) := fun t => (curve_deriv Γ Ω t).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
  intro x hx
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(curve_deriv Γ Ω x).deriv, transient]
  have hs : 0 ≤ sine (Ω ^ 2 - Γ ^ 2 / 16) x := by
    unfold sine
    rw [ite_eq_right (not_lt.mpr (sub_nonpos.mpr hΩ))]
    split
    · exact hx0
    · exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (by positivity)
  positivity

/-- At critical drive the oscillation factor reduces to a linear term. -/
theorem curve_critical (hΩ : Ω ^ 2 = Γ ^ 2 / 16) (t : ℝ) :
    curve Γ Ω t = 1 - exp (-(3 * Γ / 4) * t) * (1 + 3 * Γ / 4 * t) := by
  simp [curve, cosine, sine, hΩ]

/-- Strong drive gives an overshoot after half a damped Rabi cycle. -/
theorem curve_half_cycle (hΩ : Γ ^ 2 / 16 < Ω ^ 2) :
    curve Γ Ω (π / √(Ω ^ 2 - Γ ^ 2 / 16)) =
      1 + exp (-(3 * Γ / 4) * (π / √(Ω ^ 2 - Γ ^ 2 / 16))) := by
  have hs := sub_pos.mpr hΩ
  have hf := (sqrt_pos.2 hs).ne'
  simp [curve, cosine, sine, hs, mul_div_cancel₀ _ hf]

end
end PhyslibQuantumOptics.Fluorescence
