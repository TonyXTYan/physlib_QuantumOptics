/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.DrivenFluorescence

/-!
# First photon and renewal of the fluorescence rate

## Overview

Before the first emission the unnormalised state is `K(t) ρ K(t)†`, where
`K(t) = exp(t (−iH − J†J/2))`. Its trace gives the probability of no emission.
To recover the unconditional emission rate at time `t`, propagate this state
from time `u` to `t` under the full master equation. Differentiating in `u`
cancels the drift, leaving just the lost contribution of the first jump.

## Key results

* `integral_firstRate` gives the cumulative first-photon probability.
* `exp_le_survival` bounds the survival probability below by `exp(−Γt)`.
* `emitted_renewal` splits the unconditional rate into the first emission
  and the subsequent emissions from the reset ground state.

## Hypotheses

Use the driven two-level atom with a single Markovian radiative channel.
Every jump is counted with perfect efficiency and time resolution. Probabilities
use a positive trace-one input and forward time. A first photon need not arrive
with probability one, for instance with zero drive from the ground state.
-/

namespace PhyslibQuantumOptics.Fluorescence

open Matrix NormedSpace PhyslibQuantumMechanics.AtomicPhysics PhyslibQuantumMechanics.Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ Δ Ω t : ℝ} {ρ : Mat}

/-- No-emission amplitude, including the non-Hermitian loss term. -/
def noJumpAmplitude (Γ Δ Ω t : ℝ) : Mat :=
  exp ((t : ℂ) • drift (drive Δ Ω) (decay Γ))

/-- The state before any photon has been emitted, weighted by survival. -/
def noJump (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : Mat :=
  noJumpAmplitude Γ Δ Ω t * ρ * (noJumpAmplitude Γ Δ Ω t)ᴴ

/-- Probability of no photon through time `t` for a density matrix at time zero. -/
def survival (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  (noJump Γ Δ Ω ρ t).trace.re

/-- Density of the first emission, before renewing from the ground state. -/
def firstRate (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  jumpRate Γ (noJump Γ Δ Ω ρ t)

/-- Instantaneous emission rate, including all earlier jumps. -/
def emitted (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) : ℝ :=
  jumpRate Γ (propagate Γ Δ Ω t ρ)

/-- Before any time has elapsed the conditional state equals the input. -/
@[simp] theorem noJump_zero (Γ Δ Ω : ℝ) (ρ : Mat) : noJump Γ Δ Ω ρ 0 = ρ := by
  simp [noJump, noJumpAmplitude]

/-- Propagation without a jump preserves positivity of the weighted state. -/
theorem noJump_posSemidef (Γ Δ Ω : ℝ) (hρ : ρ.PosSemidef) (t : ℝ) :
    (noJump Γ Δ Ω ρ t).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

/-- The first-emission density is nonnegative for every positive input. -/
theorem firstRate_nonneg (Γ Δ Ω : ℝ) (hρ : ρ.PosSemidef) (t : ℝ) :
    0 ≤ firstRate Γ Δ Ω ρ t :=
  ((noJump_posSemidef Γ Δ Ω hρ t).mul_mul_conjTranspose_same (decay Γ ())).trace_nonneg.1

/-- Removing the gain term from the Lindblad equation gives exactly the
derivative of the state weighted by survival. -/
theorem hasDerivAt_noJump (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) :
    HasDerivAt (noJump Γ Δ Ω ρ)
      (generator (drive Δ Ω) (decay Γ) (noJump Γ Δ Ω ρ t) -
        decay Γ () * noJump Γ Δ Ω ρ t * (decay Γ ())ᴴ) t := by
  let G := drift (drive Δ Ω) (decay Γ)
  have hd : HasDerivAt (noJumpAmplitude Γ Δ Ω) (G * noJumpAmplitude Γ Δ Ω t) t :=
    PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
      (hasDerivAt_exp_smul_const' (𝕂 := ℂ) G (t : ℂ))
  rw [generator_eq_drift (drive_hermitian Δ Ω), Fintype.sum_unique,
    show (default : Unit) = () by rfl, add_sub_cancel_right]
  have hs : HasDerivAt (fun r => (noJumpAmplitude Γ Δ Ω r)ᴴ)
      (G * noJumpAmplitude Γ Δ Ω t)ᴴ t := hd.star
  apply ((hd.mul_const ρ).mul hs).congr_deriv
  simp only [noJump, G, conjTranspose_mul, Matrix.mul_assoc]

private def jumpRateCLM (Γ : ℝ) : Mat →L[ℝ] ℝ :=
  Complex.reCLM.comp (((traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mulLeftRight ℂ Mat (decay Γ ()) (decay Γ ())ᴴ)).restrictScalars ℝ)

/-- The first-emission density varies continuously with time. -/
theorem firstRate_continuous (Γ Δ Ω : ℝ) (ρ : Mat) : Continuous (firstRate Γ Δ Ω ρ) :=
  (jumpRateCLM Γ).continuous.comp <|
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_noJump Γ Δ Ω ρ t).continuousAt

/-- The rate including all intervening emissions is continuous in time. -/
theorem emitted_continuous (Γ Δ Ω : ℝ) (ρ : Mat) : Continuous (emitted Γ Δ Ω ρ) :=
  (jumpRateCLM Γ).continuous.comp <| continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_evolve (drive Δ Ω) (decay Γ) ρ t).continuousAt

/-- The lost trace per unit time is the first-photon density. -/
theorem hasDerivAt_survival (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) :
    HasDerivAt (survival Γ Δ Ω ρ) (-firstRate Γ Δ Ω ρ t) t := by
  let L := Complex.reCLM.comp
    ((traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
  apply (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_noJump Γ Δ Ω ρ t)).congr_deriv
  change (_ - _ : Mat).trace.re = _
  rw [trace_sub, trace_generator, zero_sub, Complex.neg_re]
  rfl

/-- The first-photon density accounts for all probability lost to emission. -/
theorem integral_firstRate (Γ Δ Ω : ℝ) (h1 : ρ.trace = 1) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, firstRate Γ Δ Ω ρ u) = 1 - survival Γ Δ Ω ρ t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_survival Γ Δ Ω ρ u)
    ((firstRate_continuous Γ Δ Ω ρ).neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, show survival Γ Δ Ω ρ 0 = 1 by
    simp [survival, h1]] at h
  linarith

/-- The instantaneous loss rate is at most Γ times the surviving probability. -/
theorem firstRate_le (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef) (t : ℝ) :
    firstRate Γ Δ Ω ρ t ≤ Γ * survival Γ Δ Ω ρ t := by
  rw [firstRate, jumpRate_eq hΓ.le, population, survival, trace_fin_two, Complex.add_re]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((noJump_posSemidef Γ Δ Ω hρ t).diag_nonneg (i := 0)).1) hΓ.le

/-- The probability of no emission is at least that for a constantly excited atom. -/
theorem exp_le_survival (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1)
    (ht : 0 ≤ t) : Real.exp (-(Γ * t)) ≤ survival Γ Δ Ω ρ t := by
  have hd : ∀ u, HasDerivAt (fun v => Real.exp (Γ * v) * survival Γ Δ Ω ρ v)
      (Real.exp (Γ * u) * (Γ * survival Γ Δ Ω ρ u - firstRate Γ Δ Ω ρ u)) u := by
    intro u
    apply ((((hasDerivAt_id' u).const_mul Γ).exp).mul
      (hasDerivAt_survival Γ Δ Ω ρ u)).congr_deriv
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (fun u =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (firstRate_le hΓ Δ Ω hρ u)))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  simpa only [mul_zero, Real.exp_zero, one_mul,
    show survival Γ Δ Ω ρ 0 = 1 by simp [survival, h1]] using hm ht

/-- There is a strictly positive probability of no jump in any finite observation window. -/
theorem integral_firstRate_lt_one (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, firstRate Γ Δ Ω ρ u) < 1 := by
  rw [integral_firstRate Γ Δ Ω h1]
  exact sub_lt_self _ ((Real.exp_pos _).trans_le (exp_le_survival hΓ Δ Ω hρ h1 ht))

/-- A first count at time `u` resets the atom to the ground state. Its
unnormalised weight is precisely the first-count density. -/
theorem first_reset (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef) (u : ℝ) :
    decay Γ () * noJump Γ Δ Ω ρ u * (decay Γ ())ᴴ =
      firstRate Γ Δ Ω ρ u • PhyslibQuantumMechanics.AtomicPhysics.ground := by
  have he := Complex.conj_eq_iff_re.mp
    ((noJump_posSemidef Γ Δ Ω hρ u).isHermitian.apply 1 1)
  rw [reset hΓ.le, firstRate, jumpRate_eq hΓ.le, population,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change _ = ((↑(Γ * (noJump Γ Δ Ω ρ u 1 1).re) : ℂ)) • _
  rw [Complex.ofReal_mul, he]

private theorem hasDerivAt_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) (t : ℝ) {u : ℝ} {f : ℝ → E} {y : E}
    (hf : HasDerivAt f (D (f u) - y) u) :
    HasDerivAt (fun v => exp (((t - v : ℝ) : ℂ) • D) (f v))
      (-(exp (((t - u : ℝ) : ℂ) • D) y)) u := by
  let L := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have he := PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) D ((t - u : ℝ) : ℂ))
  have hr := he.scomp u ((hasDerivAt_id' u).const_sub t)
  apply ((L.hasFDerivAt.comp_hasDerivAt u hr).clm_apply hf).congr_deriv
  simp only [Function.comp_apply, neg_smul, one_smul, map_neg, map_sub]
  change -exp (((t - u : ℝ) : ℂ) • D) (D (f u)) +
    (exp (((t - u : ℝ) : ℂ) • D) (D (f u)) - exp (((t - u : ℝ) : ℂ) • D) y) = _
  abel

/-- Moving the boundary between the no-jump and full evolutions removes the
trajectories whose first emission occurs at that boundary. -/
private theorem hasDerivAt_boundary (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef) (t u : ℝ) :
    HasDerivAt (fun v => propagate Γ Δ Ω (t - v) (noJump Γ Δ Ω ρ v))
      (-(firstRate Γ Δ Ω ρ u •
        propagate Γ Δ Ω (t - u) PhyslibQuantumMechanics.AtomicPhysics.ground)) u := by
  have hd := hasDerivAt_noJump Γ Δ Ω ρ u
  rw [first_reset hΓ Δ Ω hρ u] at hd
  have he := hasDerivAt_transport (generator (drive Δ Ω) (decay Γ)) t hd
  rw [ContinuousLinearMap.map_smul_of_tower] at he
  exact he

/-- A photon at `t` is either the first, or follows a first photon at `u`
and evolution from the ground state for the remaining time. The identity
holds algebraically for all real `t` and describes counts for `t ≥ 0`. -/
theorem emitted_renewal (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef) (t : ℝ) :
    emitted Γ Δ Ω ρ t = firstRate Γ Δ Ω ρ t +
      ∫ u in (0 : ℝ)..t, firstRate Γ Δ Ω ρ u *
        emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground (t - u) := by
  let f (u : ℝ) := jumpRate Γ (propagate Γ Δ Ω (t - u) (noJump Γ Δ Ω ρ u))
  let g (u : ℝ) := firstRate Γ Δ Ω ρ u *
    emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground (t - u)
  have hd : ∀ u, HasDerivAt f (-g u) u := by
    intro u
    apply ((jumpRateCLM Γ).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_boundary hΓ Δ Ω hρ t u)).congr_deriv
    rw [map_neg, map_smul, smul_eq_mul]
    rfl
  have hc : Continuous g :=
    (firstRate_continuous Γ Δ Ω ρ).mul <|
      (emitted_continuous Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground).comp
        (continuous_const.sub continuous_id')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, show f 0 = emitted Γ Δ Ω ρ t by simp [f, emitted],
    show f t = firstRate Γ Δ Ω ρ t by simp [f, firstRate]] at h
  change _ = _ + ∫ u in (0 : ℝ)..t, g u
  linarith

end
end PhyslibQuantumOptics.Fluorescence
