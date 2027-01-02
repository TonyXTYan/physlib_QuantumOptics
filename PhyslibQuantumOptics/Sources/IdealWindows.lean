/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.JointCovariance
import PhyslibQuantumOptics.Sources.CountTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A pair of ideal fluorescence records

## Overview

For the driven two-level atom the trace of a count map agrees with the
renewal formula in `CountLaw`. Retaining the map itself gives the state
passed into a later window. During an intervening gap the atom evolves
with all its emissions present, although none of them is included in the
two counts.

## Key results

* `prob_eq_photonCount` connects the count maps to the renewal law.
* `pair_law` gives a normalised distribution and both marginals.
* `pair_empty` expresses the chance of two empty records as a trace of
  successive no-emission, full and no-emission evolutions.
* `adjacent_sum` recovers the longer-window law by adding adjacent counts.
* `pair_tail` controls the mass outside a rectangular count table.

## Hypotheses

Use one stationary atom with positive linewidth, fixed drive and
detuning, immediate radiative reset and an ideal counter. Durations and
gaps are nonnegative. Zero drive and zero durations are allowed.
-/

namespace PhyslibQuantumOptics.Fluorescence.Ideal

open PhyslibQuantumOptics.Counting PhyslibQuantumMechanics
open PhyslibQuantumMechanics.AtomicPhysics PhyslibQuantumMechanics.Lindblad
open Matrix NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

local notation "Op" => Mat →L[ℂ] Mat

variable {Γ Δ Ω t g s : ℝ}

/-- One registered emission in the radiative channel. -/
def gain (Γ : ℝ) : Op :=
  ContinuousLinearMap.mulLeftRight ℂ Mat (decay Γ ()) (decay Γ ())ᴴ

/-- The master equation without the gain from a photon count. -/
def quiet (Γ Δ Ω : ℝ) : Op := generator (drive Δ Ω) (decay Γ) - gain Γ

private theorem deriv_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) (x : E) (r : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((u:ℂ) • D) x) (D (exp ((r:ℂ) • D) x)) r := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) D (r:ℂ)
  have e := (ContinuousLinearMap.apply ℂ E x).hasFDerivAt.comp_hasDerivAt (r:ℂ) h
  exact Dynamics.hasDerivAt_comp_ofReal e

/-- The no-count semigroup agrees with propagation by the effective
non-Hermitian Hamiltonian. -/
theorem quiet_eq (Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) :
    exp ((t:ℂ) • quiet Γ Δ Ω) ρ = noJump Γ Δ Ω ρ t := by
  let D := quiet Γ Δ Ω
  have hd := deriv_exp D ρ
  have h := ODE_solution_unique_univ (v := fun _ => (D : Mat → Mat))
    (s := fun _ => Set.univ) (K := ‖D‖₊) (t₀ := 0)
    (fun _ => D.lipschitzWith.lipschitzOnWith)
    (fun u => ⟨hd u, Set.mem_univ _⟩)
    (fun u => ⟨hasDerivAt_noJump Γ Δ Ω ρ u, Set.mem_univ _⟩)
    (by simp)
  exact congrFun h t

/-- Removing the record restores the full Lindblad evolution. -/
theorem full_eq (Γ Δ Ω t : ℝ) : exp ((t:ℂ) • (quiet Γ Δ Ω + gain Γ)) =
    evolve (drive Δ Ω) (decay Γ) t := by rw [quiet, sub_add_cancel, evolve]

/-- Ideal counter with a prescribed observation duration. -/
def counter (Γ Δ Ω : ℝ) {t : ℝ} (ht : 0 ≤ t) : Window (Fin 2) :=
  window (quiet Γ Δ Ω) (gain Γ) ht
    (fun u _ ρ hρ => by rw [quiet_eq]; exact noJump_posSemidef Γ Δ Ω hρ u)
    (fun {_} hρ => hρ.mul_mul_conjTranspose_same (decay Γ ()))
    (fun ρ => by rw [full_eq, trace_evolve_of_matrix])

/-- The sum of all outcome maps leaves a stationary input unchanged. -/
theorem total_fixed (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) :
    (counter Γ Δ Ω ht).total (stationary Γ Δ Ω) = stationary Γ Δ Ω := by
  change exp ((t:ℂ) • (quiet Γ Δ Ω + gain Γ)) _ = _
  rw [full_eq]
  exact stationary_fixed hΓ Δ Ω t

private theorem trace_branch (hΓ : 0 < Γ) (Δ Ω : ℝ) {ρ : Mat} (hρ : ρ.PosSemidef)
    (h1 : ρ.trace = 1) (n : ℕ) (t : ℝ) :
    (branch (quiet Γ Δ Ω) (gain Γ) n t ρ).trace.re =
      Renewal.count (firstRate Γ Δ Ω ρ)
        (firstRate Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) n t := by
  induction n generalizing t ρ with
  | zero =>
    simp only [branch_zero, quiet_eq, Renewal.count, integral_firstRate Γ Δ Ω h1, sub_sub_cancel]
    rfl
  | succ n ih =>
    let D := quiet Γ Δ Ω
    let J := gain Γ
    let F (u : ℝ) := branch D J n (t-u) * (J * branch D J 0 u)
    have hc : Continuous F := by unfold F; fun_prop
    have hp : Continuous (fun u => F u ρ) := by fun_prop
    change weight (Fin 2) ((∫ u in (0 : ℝ)..t, F u) ρ) = _
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 t),
      ← (weight (Fin 2)).intervalIntegral_comp_comm (hp.intervalIntegrable _ _),
      Renewal.count, Renewal.conv]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hr : J (branch D J 0 u ρ) =
        firstRate Γ Δ Ω ρ u • PhyslibQuantumMechanics.AtomicPhysics.ground := by
      unfold D
      rw [branch_zero, quiet_eq]
      exact first_reset hΓ Δ Ω hρ u
    unfold F
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hr,
      ContinuousLinearMap.map_smul_of_tower, map_smul, smul_eq_mul]
    exact congrArg (firstRate Γ Δ Ω ρ u * ·)
      (ih ground_posSemidef (density_trace ..) (t-u))

/-- The real trace of each ideal count map is precisely the renewal
probability from the original single-window calculation. -/
theorem prob_eq_photonCount (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (counter Γ Δ Ω ht).prob (stationary Γ Δ Ω) n = photonCount Γ Δ Ω t n :=
  trace_branch hΓ Δ Ω (stationary_posSemidef hΓ Δ Ω) (stationary_trace ..) n t

/-- Ideal observations of durations t and s, separated by a gap of length g.
The atom starts at stationarity and is left undisturbed in the gap. -/
def pair (Γ Δ Ω t g s : ℝ) (n m : ℕ) : ℝ :=
  (branch (quiet Γ Δ Ω) (gain Γ) m s (propagate Γ Δ Ω g
    (branch (quiet Γ Δ Ω) (gain Γ) n t (stationary Γ Δ Ω)))).trace.re

/-- Both marginals are the original count laws. Their joint distribution
has total mass one with the atom carried from one window to the next. -/
theorem pair_law (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    (∀ n m, 0 ≤ pair Γ Δ Ω t g s n m) ∧
    HasSum (fun p : ℕ × ℕ => pair Γ Δ Ω t g s p.1 p.2) 1 ∧
    (∀ n, HasSum (pair Γ Δ Ω t g s n) (photonCount Γ Δ Ω t n)) ∧
    (∀ m, HasSum (fun n => pair Γ Δ Ω t g s n m) (photonCount Γ Δ Ω s m)) := by
  let A := counter Γ Δ Ω ht
  let B := counter Γ Δ Ω hs
  let G := evolve (drive Δ Ω) (decay Γ) g
  let ρ := stationary Γ Δ Ω
  have htr : ∀ σ, (G σ).trace = σ.trace := trace_evolve_of_matrix _ _ _
  have hpos : ∀ {σ}, σ.PosSemidef → (G σ).PosSemidef :=
    fun {_} hσ => posSemidef_evolve (drive_hermitian Δ Ω) (decay Γ) hg hσ
  obtain ⟨hp, hn⟩ := joint_law A B G hpos htr (stationary_posSemidef hΓ Δ Ω)
    (stationary_trace ..)
  refine ⟨hp, hn, ?_, ?_⟩
  · intro n
    rw [← prob_eq_photonCount hΓ Δ Ω ht]
    exact joint_first A B G ρ htr n
  · intro m
    have he : G (A.total ρ) = ρ := by
      unfold A ρ
      rw [total_fixed hΓ]
      exact stationary_fixed hΓ Δ Ω g
    have h := joint_second A B G ρ m
    rw [he] at h
    rw [← prob_eq_photonCount hΓ Δ Ω hs]
    exact h

/-- Silence during each observation does not exclude emissions during
the gap. Only the evolution in that gap contains the jump gain. -/
theorem pair_empty (Γ Δ Ω t g s : ℝ) :
    pair Γ Δ Ω t g s 0 0 =
      survival Γ Δ Ω (propagate Γ Δ Ω g (noJump Γ Δ Ω (stationary Γ Δ Ω) t)) s := by
  simp only [pair, branch_zero, quiet_eq, survival]

/-- For adjacent windows, summing all pairs whose counts add to k gives
the count probability for the whole interval. -/
theorem adjacent_sum (hΓ : 0 < Γ) (Δ Ω t s : ℝ) (k : ℕ) :
    (∑ n ∈ Finset.range (k+1), pair Γ Δ Ω t 0 s n (k-n)) = photonCount Γ Δ Ω (t+s) k := by
  have he := trace_branch hΓ Δ Ω (stationary_posSemidef hΓ Δ Ω) (stationary_trace ..) k (t+s)
  unfold photonCount
  rw [← he, branch_add, _root_.sum_apply, Matrix.trace_sum, Complex.re_sum]
  simp only [pair, propagate_zero, mul_apply_eq_comp]

/-- For a rectangular count table the omitted probability is bounded by
the sum of the two single-window bounds. The gap can have any length. -/
theorem pair_tail (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N M : ℕ) :
    |1 - ∑ n ∈ Finset.range (N+1), ∑ m ∈ Finset.range (M+1), pair Γ Δ Ω t g s n m| ≤
      Real.exp (a*t) * (Γ / (Γ+a)) ^ (N+1) + Real.exp (b*s) * (Γ / (Γ+b)) ^ (M+1) := by
  obtain ⟨hp, htot, hA, hB⟩ := pair_law hΓ Δ Ω ht hg hs
  have htotal := sum_le_hasSum (Finset.range (N+1) ×ˢ Finset.range (M+1))
    (fun _ _ => hp _ _) htot
  rw [Finset.sum_product] at htotal
  rw [abs_of_nonneg (sub_nonneg.mpr htotal)]
  have hrow : HasSum
      (fun n => ∑ m ∈ Finset.range (M+1), pair Γ Δ Ω t g s n m)
      (∑ m ∈ Finset.range (M+1), photonCount Γ Δ Ω s m) :=
    hasSum_sum (f := fun m n => pair Γ Δ Ω t g s n m) (fun m _ => hB m)
  have h := sum_le_hasSum (Finset.range (N+1))
    (fun n _ => sub_nonneg.mpr (sum_le_hasSum _ (fun m _ => hp n m) (hA n)))
    ((htot.prod_fiberwise hA).sub hrow)
  rw [Finset.sum_sub_distrib] at h
  linarith only [h, (abs_le.mp (count_tail hΓ Δ Ω ht ha N)).2,
    (abs_le.mp (count_tail hΓ Δ Ω hs hb M)).2]

private theorem short_tail (hΓ : 0 < Γ) (r : ℝ) (hr : Γ*r ≤ 20)
    {N : ℕ} (hN : 160 = N) {ε : ℝ} (he : 1e-84 = ε) :
    Real.exp (7*Γ*r) * (Γ / (Γ+7*Γ)) ^ (N+1) < ε/2 := by
  subst N ε
  have he : Real.exp (7*Γ*r) ≤ (2.72 : ℝ) ^ 140 := by
    calc
      Real.exp (7*Γ*r) ≤ Real.exp (140 * 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 ^ 140 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 140 := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) _
  rw [show Γ / (Γ+7*Γ) = 1/8 by field_simp; ring]
  calc
    _ ≤ (2.72 : ℝ) ^ 140 * (1/8) ^ (160+1) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ < _ := by norm_num

/-- Keeping 0 through 160 in each of two ideal windows no longer than
twenty lifetimes omits less than 10⁻⁸⁴ of the joint probability.
This does not control rounding error or the error in weighted moments. -/
theorem pair_tail_twenty (hΓ : 0 < Γ) (Δ Ω : ℝ) (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hs : 0 ≤ s) (h₁ : Γ*t ≤ 20) (h₂ : Γ*s ≤ 20) :
    |1 - ∑ n ∈ Finset.range (160+1), ∑ m ∈ Finset.range (160+1), pair Γ Δ Ω t g s n m| <
      1e-84 := by
  have ha : 0 ≤ 7*Γ := by positivity
  generalize hN : 160 = N
  generalize he : (1e-84 : ℝ) = ε
  have hi := add_lt_add (short_tail hΓ t h₁ hN he) (short_tail hΓ s h₂ hN he)
  rw [add_halves] at hi
  exact (pair_tail hΓ Δ Ω ht hg hs ha ha N N).trans_lt hi

end
end PhyslibQuantumOptics.Fluorescence.Ideal
