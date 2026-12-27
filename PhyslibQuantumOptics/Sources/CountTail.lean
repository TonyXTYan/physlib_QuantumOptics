/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountLaw

/-!
# An exponential bound on omitted photon counts

## Overview

Numerical count distributions stop at some largest count n. The event
that the window contains more than n photons requires n + 1 arrivals.
Discount each waiting time u by `exp(−a u)`. A waiting period contributes
at most `Γ/(Γ+a)`, because the conditional emission rate is bounded by Γ.
The sum of the waiting times is at most the window duration T, so undoing
the discount costs at most one factor `exp(a T)` for the whole event.

## Key results

* `discounted_firstRate_le` bounds the discounted arrival probability
  for any initial density matrix.
* `count_tail` bounds the missing mass when counts 0 through n are kept.

## Hypotheses

Use the same ideal two-level photon-counting model as in `CountLaw`.
The decay rate Γ is positive, the detuning and drive are real, and the
window duration and discount rate are nonnegative. This bound concerns
truncation in photon number alone. Discretisation and rounding errors
in numerical probabilities require separate checks.
-/

namespace PhyslibQuantumOptics.Fluorescence

open PhyslibQuantumMechanics.AtomicPhysics Renewal intervalIntegral
open scoped ComplexOrder
noncomputable section

variable {Γ Δ Ω T a : ℝ} {ρ : Mat}

/-- The first-emission probability density integrated with an exponential
discount is bounded by the Laplace transform of an exponential wait at
the maximum possible emission rate. -/
theorem discounted_firstRate_le (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (hT : 0 ≤ T) (ha : 0 ≤ a) :
    (∫ u in (0 : ℝ)..T, Real.exp (-(a * u)) * firstRate Γ Δ Ω ρ u) ≤ Γ / (Γ + a) := by
  let R := firstRate Γ Δ Ω ρ
  let S := survival Γ Δ Ω ρ
  let D := fun u => Real.exp (-(a * u))
  have hR : Continuous R := firstRate_continuous Γ Δ Ω ρ
  have hS : Continuous S := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_survival Γ Δ Ω ρ t).continuousAt
  have hD : Continuous D := by unfold D; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun t => -(D t * S t)) (D u * (a * S u + R u)) u := by
    convert! ((((hasDerivAt_id' u).const_mul a).neg.exp).mul
      (hasDerivAt_survival Γ Δ Ω ρ u)).neg using 1
    unfold D S R
    simp only [Pi.neg_apply]
    ring
  let H := fun t => D t * (a * S t + R t)
  have hi := (by unfold H; fun_prop : Continuous H).intervalIntegrable
    (μ := MeasureTheory.volume) 0 T
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  have h0 : D 0 * S 0 = 1 := by simp [D, S, survival, h1]
  have hpos : 0 ≤ D T * S T := mul_nonneg (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans (exp_le_survival hΓ Δ Ω hρ h1 hT))
  have hle : (∫ u in (0 : ℝ)..T, H u) ≤ 1 := by
    rw [h, h0]
    linarith
  apply (le_div_iff₀ (by positivity : 0 < Γ + a)).mpr
  refine le_trans ?_ (mul_le_of_le_one_left hΓ.le hle)
  rw [← integral_mul_const, ← integral_mul_const]
  have hj := (hD.mul hR).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  apply integral_mono_on hT (hj.mul_const _) (hi.mul_const _)
  intro u _
  have hr : R u ≤ Γ * S u := firstRate_le hΓ Δ Ω hρ u
  change D u * R u * (Γ + a) ≤ D u * (a * S u + R u) * Γ
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hr ha])
    (Real.exp_pos _).le

private def omitted (f₀ f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 - ∑ i ∈ Finset.range n, count f₀ f i t

private lemma omitted_continuous {f : ℝ → ℝ} (hf : Waiting f) (n : ℕ) :
    Continuous (omitted f f n) :=
  continuous_const.sub (continuous_finsetSum (Finset.range n) (fun i _ => continuous_count hf hf i))

private lemma omitted_succ {f₀ f : ℝ → ℝ} (h₀ : Continuous f₀) (hf : Waiting f) (n : ℕ)
    (t : ℝ) : omitted f₀ f (n + 1) t = conv f₀ (omitted f f n) t := by
  let F := fun (i : ℕ) (u : ℝ) => f₀ u * count f f i (t - u)
  have hi (i : ℕ) : IntervalIntegrable (F i) MeasureTheory.volume 0 t := by
    have h := continuous_count hf hf i
    exact (by unfold F; fun_prop : Continuous (F i)).intervalIntegrable _ _
  have hs := continuous_finsetSum (Finset.range n) (f := F) (fun i _ =>
    h₀.mul ((continuous_count hf hf i).comp (continuous_const.sub continuous_id')))
  have hconv : conv f₀ (omitted f f n) t =
      ∫ u in (0 : ℝ)..t, f₀ u - ∑ i ∈ Finset.range n, F i u := by
    simp only [conv, omitted, F, mul_sub, mul_one, Finset.mul_sum]
  rw [hconv, integral_sub (h₀.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    integral_finsetSum (fun i _ => hi i), omitted, Finset.sum_range_succ']
  simp only [count, conv, F]
  ring

private theorem omitted_bound (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (hT : 0 ≤ T) (ha : 0 ≤ a) (n : ℕ) :
    |omitted (firstRate Γ Δ Ω ρ)
      (firstRate Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) n T| ≤
      Real.exp (a * T) * (Γ / (Γ + a)) ^ n := by
  let f := firstRate Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground
  have hf : Waiting f :=
    ⟨firstRate_continuous Γ Δ Ω _, fun t _ => firstRate_nonneg Γ Δ Ω ground_posSemidef t,
      fun t ht => integral_firstRate_lt_one hΓ Δ Ω ground_posSemidef (density_trace ..) ht⟩
  induction n generalizing ρ T with
  | zero =>
    simpa [omitted] using Real.one_le_exp (mul_nonneg ha hT)
  | succ n ih =>
    let R := firstRate Γ Δ Ω ρ
    let K := Real.exp (a * T) * (Γ / (Γ + a)) ^ n
    have hK : 0 ≤ K := by unfold K; positivity
    have hr : Continuous R := firstRate_continuous Γ Δ Ω ρ
    have ho := omitted_continuous hf n
    have hi : Continuous (fun u => |R u * omitted f f n (T - u)|) :=
      (hr.mul (ho.comp (continuous_const.sub continuous_id'))).abs
    have hj : Continuous (fun u => K * (Real.exp (-(a * u)) * R u)) := by fun_prop
    rw [omitted_succ hr hf, conv]
    apply (abs_integral_le_integral_abs hT).trans
    refine (integral_mono_on hT (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _) ?_).trans ?_
    · intro u hu
      have hru : 0 ≤ R u := firstRate_nonneg Γ Δ Ω hρ u
      rw [abs_mul, abs_of_nonneg hru]
      apply (mul_le_mul_of_nonneg_left
        (ih ground_posSemidef (density_trace ..) (sub_nonneg.mpr hu.2)) hru).trans_eq
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]
      unfold K
      ring
    · rw [integral_const_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (discounted_firstRate_le hΓ Δ Ω hρ h1 hT ha) hK

/-- **Truncation at n photons.** Each additional retained count reduces
the bound by the factor `Γ/(Γ+a)` at a fixed discount rate `a ≥ 0`.
The estimate works uniformly in detuning and drive, including zero drive. -/
theorem count_tail (hΓ : 0 < Γ) (Δ Ω : ℝ) (hT : 0 ≤ T) (ha : 0 ≤ a) (n : ℕ) :
    |1 - ∑ i ∈ Finset.range (n + 1), photonCount Γ Δ Ω T i| ≤
      Real.exp (a * T) * (Γ / (Γ + a)) ^ (n + 1) :=
  omitted_bound hΓ Δ Ω (stationary_posSemidef hΓ Δ Ω) (density_trace ..) hT ha (n + 1)

end
end PhyslibQuantumOptics.Fluorescence
