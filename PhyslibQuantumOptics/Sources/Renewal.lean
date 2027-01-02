/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Photon counts from successive waiting times

## Overview

The first photon need not have the same waiting law as a photon after a
reset. Use density `f₀` for the first delay and `f` after every emission.
The window has length `T`. Either no photon arrives or the first arrives
at `u ≤ T` and counting starts afresh in a window of length `T − u`.

For a fixed finite window the chance of a further arrival is bounded
above by `p = ∫₀ᵀ f < 1`. The error after summing the first n terms is
controlled by a quadratic polynomial in n times a geometric factor.
This proves normalisation and both moment identities without interchanging
an infinite series and an integral.

## Key results

* `count_nonneg` gives nonnegative count probabilities, including at zero time.
* `truncation_error` bounds the missed probability for a finite count cutoff.
* `hasSum_count` proves normalisation from just the two waiting densities.
* `law` identifies the first two factorial moments with the predictions
  of the renewal equations.

## Hypotheses

Use continuous waiting densities, nonnegative for nonnegative delays,
with strictly positive survival at every finite time. The renewal model
assumes identical independent waits after a reset. It allows a positive
probability of never seeing another photon. The moment formulas take
continuous solutions of the two ground-state renewal equations as inputs.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence.Renewal

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Convolution over the time available since the window opened. -/
def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, f u * g (t - u)

/-- With continuous inputs, the time convolution is continuous. -/
theorem continuous_conv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv f g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t u => f u * g (t - u))
    (by unfold Function.uncurry; fun_prop) continuous_id'

/-- A waiting density with positive survival at every finite time. -/
structure Waiting (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  mass_lt_one : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) < 1

/-- Probability of exactly n counts during time t. The first waiting
density is `f₀` and the one following every reset is `f`. -/
def count (f₀ f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => 1 - ∫ u in (0 : ℝ)..t, f₀ u
  | n + 1 => conv f₀ (count f f n)

variable {f₀ f g m b : ℝ → ℝ} {T t : ℝ}

/-- The probability of each count varies continuously with the window length. -/
theorem continuous_count (h₀ : Waiting f₀) (hf : Waiting f) (n : ℕ) :
    Continuous (count f₀ f n) := by
  induction n generalizing f₀ with
  | zero =>
    rw [count]
    exact continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b => h₀.continuous.intervalIntegrable a b) 0)
  | succ n ih =>
    rw [count]
    exact continuous_conv h₀.continuous (ih hf)

/-- Only nonnegative waiting times are used in a physical window. -/
theorem count_nonneg (h₀ : Waiting f₀) (hf : Waiting f) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ count f₀ f n t := by
  induction n generalizing f₀ t with
  | zero =>
    rw [count]
    exact (sub_pos.mpr (h₀.mass_lt_one t ht)).le
  | succ n ih =>
    rw [count, conv]
    exact intervalIntegral.integral_nonneg ht fun u hu =>
      mul_nonneg (h₀.nonneg u hu.1) (ih hf (sub_nonneg.mpr hu.2))

/-- On a finite window the time convolution contracts the uniform bound
by at least the probability that no photon arrives before the window ends. -/
theorem Waiting.conv_bound (hf : Waiting f) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x ∈ Icc 0 T, |g x| ≤ M) (ht : t ∈ Icc 0 T) :
    |conv f g t| ≤ (∫ u in (0 : ℝ)..T, f u) * M := by
  have hM0 := (abs_nonneg _).trans (hM t ht)
  have hp : (∫ u in (0 : ℝ)..t, f u) ≤ ∫ u in (0 : ℝ)..T, f u :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => hf.nonneg u hu.1.le))
      (hf.continuous.intervalIntegrable _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hp hM0)
  rw [← intervalIntegral.integral_mul_const, conv]
  apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
  have hc := hf.continuous
  refine intervalIntegral.integral_mono_on ht.1
    ((by fun_prop : Continuous fun u => |f u * g (t - u)|).intervalIntegrable _ _)
    ((hc.mul continuous_const).intervalIntegrable _ _) ?_
  intro u hu
  rw [abs_mul, abs_of_nonneg (hf.nonneg u hu.1)]
  exact mul_le_mul_of_nonneg_left (hM _ ⟨sub_nonneg.mpr hu.2,
    (sub_le_self t hu.1).trans ht.2⟩) (hf.nonneg u hu.1)

/-! ## Quadratic functions of the count

For mass, mean and second factorial moment take respectively the three
coordinate vectors for `(a,d,e)`. Counting one photon shifts the coefficients
to `(a+d,d+2e,e)`. The same shift acts on a finite sum and its predicted value.
-/

private def value (a d e x y : ℝ) : ℝ := a + d * x + e * y

private def weight (a d e : ℝ) (n : ℕ) : ℝ :=
  value a d e n ((n : ℝ) * ((n : ℝ) - 1))

private lemma weight_succ (a d e : ℝ) (n : ℕ) :
    weight a d e (n + 1) = weight (a + d) (d + 2 * e) e n := by
  simp only [weight, value, Nat.cast_add, Nat.cast_one]
  ring

private def subtotal (f₀ f : ℝ → ℝ) (a d e : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, count f₀ f i t * weight a d e i

private lemma continuous_subtotal (hf : Waiting f) (a d e : ℝ) (n : ℕ) :
    Continuous (subtotal f f a d e n) :=
  continuous_finsetSum _ (fun i _ => (continuous_count hf hf i).mul continuous_const)

private lemma subtotal_succ (h₀ : Waiting f₀) (hf : Waiting f) (a d e : ℝ) (n : ℕ) (t : ℝ) :
    subtotal f₀ f a d e (n + 1) t =
      conv f₀ (subtotal f f (a + d) (d + 2 * e) e n) t + count f₀ f 0 t * a := by
  rw [subtotal, Finset.sum_range_succ', show weight a d e 0 = a by simp [weight, value]]
  congr 1
  let F := fun (i : ℕ) (u : ℝ) => f₀ u * (count f f i (t - u) * weight (a + d) (d + 2 * e) e i)
  have hi (i : ℕ) : IntervalIntegrable (F i) volume 0 t := by
    have h := continuous_count hf hf i
    have h' := h₀.continuous
    exact (by unfold F; fun_prop : Continuous (F i)).intervalIntegrable _ _
  have hterm (i : ℕ) :
      count f₀ f (i + 1) t * weight a d e (i + 1) = ∫ u in (0 : ℝ)..t, F i u := by
    rw [count, conv, weight_succ, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro u _
    exact mul_assoc _ _ _
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  simp only [conv, subtotal, F, Finset.mul_sum]

private lemma value_succ (h₀ : Waiting f₀) (hm : Continuous m) (hb : Continuous b)
    (f : ℝ → ℝ) (a d e t : ℝ) :
    value a d e (conv f₀ (fun u => 1 + m u) t) (conv f₀ (fun u => 2 * m u + b u) t) =
      conv f₀ (fun u => value (a + d) (d + 2 * e) e (m u) (b u)) t + count f₀ f 0 t * a := by
  have h := h₀.continuous
  let X := fun u => f₀ u * (1 + m (t - u))
  let Y := fun u => f₀ u * (2 * m (t - u) + b (t - u))
  have hc : conv f₀ (fun u => value (a + d) (d + 2 * e) e (m u) (b u)) t =
      ∫ u in (0 : ℝ)..t, f₀ u * a + d * X u + e * Y u := by
    apply intervalIntegral.integral_congr
    intro u _
    unfold value X Y
    ring
  have hi := h.intervalIntegrable (μ := volume) 0 t
  have hx := (by unfold X; fun_prop : Continuous X).intervalIntegrable (μ := volume) 0 t
  have hy := (by unfold Y; fun_prop : Continuous Y).intervalIntegrable (μ := volume) 0 t
  rw [hc, intervalIntegral.integral_add ((hi.mul_const a).add (hx.const_mul d)) (hy.const_mul e),
    intervalIntegral.integral_add (hi.mul_const a) (hx.const_mul d),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, count]
  unfold value conv X Y
  ring


private lemma error_step (h₀ : Waiting f₀) (hf : Waiting f) (hm : Continuous m)
    (hb : Continuous b) (ht : t ∈ Icc 0 T) {a d e R : ℝ} {n : ℕ}
    (hR : ∀ x ∈ Icc 0 T,
      |subtotal f f (a + d) (d + 2 * e) e n x -
        value (a + d) (d + 2 * e) e (m x) (b x)| ≤ R) :
    |subtotal f₀ f a d e (n + 1) t -
      value a d e (conv f₀ (fun u => 1 + m u) t)
        (conv f₀ (fun u => 2 * m u + b u) t)| ≤ (∫ u in (0 : ℝ)..T, f₀ u) * R := by
  let s := subtotal f f (a + d) (d + 2 * e) e n
  let v := fun x => value (a + d) (d + 2 * e) e (m x) (b x)
  have hs : Continuous s := continuous_subtotal hf _ _ _ _
  have hv : Continuous v := by unfold v value; fun_prop
  have h := h₀.continuous
  have hdif : conv f₀ s t - conv f₀ v t = conv f₀ (fun x => s x - v x) t := by
    unfold conv
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u => f₀ u * s (t - u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => f₀ u * v (t - u)).intervalIntegrable _ _)]
    simp only [mul_sub]
  rw [subtotal_succ h₀ hf, value_succ h₀ hm hb f, add_sub_add_right_eq_sub, hdif]
  exact h₀.conv_bound (hs.sub hv) hR ht

/-! ## Total probability without assumptions on moments -/

private lemma mass_step (h₀ : Waiting f₀) (hf : Waiting f) (ht : t ∈ Icc 0 T)
    {n : ℕ} {R : ℝ} (hR : ∀ x ∈ Icc 0 T, |(∑ i ∈ Finset.range n, count f f i x) - 1| ≤ R) :
    |(∑ i ∈ Finset.range (n + 1), count f₀ f i t) - 1| ≤ (∫ u in (0 : ℝ)..T, f₀ u) * R := by
  have hc : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  simpa [subtotal, weight, value] using
    error_step (a := 1) (d := 0) (e := 0) (n := n) (R := R) h₀ hf hc hc ht
      (by simpa [subtotal, weight, value] using hR)

/-- Keeping counts from zero through n misses at most the chance of the
first arrival times the nth power of the chance of a post-reset arrival,
each evaluated over the whole observation window. -/
theorem truncation_error (h₀ : Waiting f₀) (hf : Waiting f) (n : ℕ) (hT : 0 ≤ T) :
    |1 - ∑ i ∈ Finset.range (n + 1), count f₀ f i T| ≤
      (∫ u in (0 : ℝ)..T, f₀ u) * (∫ u in (0 : ℝ)..T, f u) ^ n := by
  rw [abs_sub_comm]
  apply mass_step h₀ hf ⟨hT, le_rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact fun x hx => mass_step hf hf hx ih

/-- The count probabilities sum to one, even without knowing the mean. -/
theorem hasSum_count (h₀ : Waiting f₀) (hf : Waiting f) (hT : 0 ≤ T) :
    HasSum (fun n => count f₀ f n T) 1 := by
  have hp : 0 ≤ ∫ u in (0 : ℝ)..T, f u :=
    intervalIntegral.integral_nonneg hT (fun u hu => hf.nonneg u hu.1)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp (hf.mass_lt_one T hT)).const_mul
    (∫ u in (0 : ℝ)..T, f₀ u)
  rw [mul_zero] at hlim
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => count_nonneg h₀ hf i hT) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
  intro n
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact truncation_error h₀ hf n hT

/-! ## First and second factorial moments -/

private def allowance (a d e M B : ℝ) (n : ℕ) : ℝ :=
  weight a d e n + (d + 2 * e * n) * M + e * B

private lemma allowance_succ (a d e M B : ℝ) (n : ℕ) :
    allowance a d e M B (n + 1) = allowance (a + d) (d + 2 * e) e M B n := by
  simp only [allowance, weight_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma value_bound {a d e x y M B : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hM : |x| ≤ M) (hB : |y| ≤ B) :
    |value a d e x y| ≤ a + d * M + e * B := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg hd]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hd)
  · rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left hB he

private theorem subtotal_bound (hf : Waiting f) (hm : Continuous m) (hb : Continuous b)
    (em : ∀ t, 0 ≤ t → m t = conv f (fun u => 1 + m u) t)
    (eb : ∀ t, 0 ≤ t → b t = conv f (fun u => 2 * m u + b u) t) {M B : ℝ}
    (hM : ∀ x ∈ Icc 0 T, |m x| ≤ M) (hB : ∀ x ∈ Icc 0 T, |b x| ≤ B)
    (n : ℕ) {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (ht : t ∈ Icc 0 T) :
    |subtotal f f a d e n t - value a d e (m t) (b t)| ≤
      (∫ u in (0 : ℝ)..T, f u) ^ n * allowance a d e M B n := by
  induction n generalizing a d e t with
  | zero =>
    rw [abs_sub_comm]
    simpa [subtotal, allowance, weight, value] using value_bound ha hd he (hM t ht) (hB t ht)
  | succ n ih =>
    rw [em t ht.1, eb t ht.1, pow_succ', mul_assoc, allowance_succ]
    apply error_step hf hf hm hb ht
    exact fun x hx => ih (by positivity) (by positivity) he hx


private lemma allowance_limit {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (a d e M B : ℝ) :
    Tendsto (fun n : ℕ => p ^ n * allowance a d e M B n) atTop (𝓝 0) := by
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp').const_mul (a + d * M + e * B)
  have h₁ := (tendsto_self_mul_const_pow_of_lt_one hp hp').const_mul (d - e + 2 * e * M)
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hp hp').const_mul e
  have h := (h₀.add h₁).add h₂
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext n
  unfold allowance weight value
  ring

private lemma weight_nonneg {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (n : ℕ) :
    0 ≤ weight a d e n := by
  unfold weight value
  cases n with
  | zero => simpa
  | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity

private theorem moment (h₀ : Waiting f₀) (hf : Waiting f) (hm : Continuous m)
    (hb : Continuous b) (em : ∀ t, 0 ≤ t → m t = conv f (fun u => 1 + m u) t)
    (eb : ∀ t, 0 ≤ t → b t = conv f (fun u => 2 * m u + b u) t) (hT : 0 ≤ T)
    {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) :
    HasSum (fun i => count f₀ f i T * weight a d e i)
      (value a d e (conv f₀ (fun u => 1 + m u) T) (conv f₀ (fun u => 2 * m u + b u) T)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hm.abs.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hb.abs.continuousOn
  have hp : 0 ≤ ∫ u in (0 : ℝ)..T, f u :=
    intervalIntegral.integral_nonneg hT (fun u hu => hf.nonneg u hu.1)
  have hlim := (allowance_limit hp (hf.mass_lt_one T hT) (a + d) (d + 2 * e) e M B).const_mul
    (∫ u in (0 : ℝ)..T, f₀ u)
  rw [mul_zero] at hlim
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_nonneg (count_nonneg h₀ hf i hT) (weight_nonneg ha hd he i)) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
  intro n
  rw [Real.norm_eq_abs]
  exact error_step h₀ hf hm hb ⟨hT, le_rfl⟩ fun x hx =>
    subtotal_bound hf hm hb em eb
      (fun u hu => hM (mem_image_of_mem _ hu)) (fun u hu => hB (mem_image_of_mem _ hu))
      n (by positivity) (by positivity) he hx

/-- The count law has mass one, mean given by the first renewal integral
and second factorial moment given by the second renewal integral. The
first density may differ from the density between successive photons. -/
theorem law (h₀ : Waiting f₀) (hf : Waiting f) (hm : Continuous m) (hb : Continuous b)
    (em : ∀ t, 0 ≤ t → m t = conv f (fun u => 1 + m u) t)
    (eb : ∀ t, 0 ≤ t → b t = conv f (fun u => 2 * m u + b u) t)
    (hT : 0 ≤ T) :
    (∀ n, 0 ≤ count f₀ f n T) ∧
    HasSum (fun n => count f₀ f n T) 1 ∧
    HasSum (fun n => count f₀ f n T * (n : ℝ)) (conv f₀ (fun u => 1 + m u) T) ∧
    HasSum (fun n => count f₀ f n T * ((n : ℝ) * ((n : ℝ) - 1)))
      (conv f₀ (fun u => 2 * m u + b u) T) := by
  refine ⟨fun n => count_nonneg h₀ hf n hT, hasSum_count h₀ hf hT, ?_, ?_⟩
  · simpa [weight, value] using moment h₀ hf hm hb em eb hT le_rfl zero_le_one le_rfl
  · simpa [weight, value] using moment h₀ hf hm hb em eb hT le_rfl le_rfl zero_le_one


end
end PhyslibQuantumOptics.Fluorescence.Renewal
