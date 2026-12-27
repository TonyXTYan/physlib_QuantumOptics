/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.DetectorEffect
import PhyslibQuantumOptics.Sources.CountResponse
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingSurvival
import PhyslibQuantumMechanics.AtomicPhysics.ShelvingRates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distinguishing shelving by two empty windows

## Overview

Keep the drive on, observe the bright transition twice and discard the
record in between. The atom is not prepared again in the gap. One
upper bound uses uniform decay of a weighted trace for two levels.
A lower bound keeps just the population originally shelved and still
dark at the end of the two windows.

## Key results

* `pair_bound` holds for any positive input and any unobserved gap.
* `shelved_bound` allows arbitrary nonnegative gate lengths and gap.
* `ordinary_quiet` and `shelved_quiet` give separated probability
  bounds in the matched-rate experiment.

## Hypotheses

Rates and durations use the inverse lifetime and lifetime as units.
In the example the two-level drive is one and the squared shelving
drive is 25/12. Both detunings are −1/2 at the nominal setting. A
fraction 1/100 of the excited population decay shelves the second
atom and its incoherent return rate is 1/100. Count only bright
photons with efficiency 1/2 and independent background rate 1/100.
-/

namespace PhyslibQuantumOptics.Detector

open Matrix PhyslibQuantumMechanics.Lindblad PhyslibQuantumMechanics.AtomicPhysics
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- The unobserved gap preserves trace. The second application of the
gate inequality needs only positivity of the surviving state. -/
theorem pair_bound {d T U G : ℝ} {ρ : Mat}
    (hd : |d + 1/2| ≤ 1/30) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hρ : ρ.PosSemidef) :
    pair (drive d 1) (decay 1) () (1/2) (1/100) T G U ρ 0 0 ≤
      (23/15)^2 * Real.exp (-(13/100) * (T+U)) * mass ρ := by
  have hH := drive_hermitian d 1
  have h₁ := gate_bound hρ hd hT
  have hp := noClick_pos (decay 1) () hH (show (1:ℝ)/2 ≤ 1 by norm_num) (1/100) hT hρ
  have h₂ := gate_bound (posSemidef_evolve hH (decay 1) hG hp) hd hU
  rw [pair_empty]
  refine h₂.trans ?_
  unfold mass
  rw [trace_evolve_of_matrix, mul_add (-((13:ℝ)/100)), Real.exp_add]
  unfold mass at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 23/15 * Real.exp (-(13/100)*U))).trans_eq (by ring)

/-- The dark diagonal element after a monitored gate is at least
its initial value times the probability of no return and no background. -/
theorem shelved_gate {Γ β κ η T : ℝ} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hη : η ≤ 1) (Δ Ω b : ℝ) {ρ : Shelving.Mat}
    (hρ : ρ.PosSemidef) (hT : 0 ≤ T) :
    Shelving.dark ρ * Real.exp (-(κ + b) * T) ≤
      Shelving.dark (noClick (Shelving.drive Δ Ω) (Shelving.jumps Γ β κ) 0 η b T ρ) := by
  let x (t : ℝ) := noClick (Shelving.drive Δ Ω) (Shelving.jumps Γ β κ) 0 η b t ρ
  have hp (t : ℝ) (ht : 0 ≤ t) : (x t).PosSemidef :=
    noClick_pos _ _ (Shelving.drive_hermitian _ _) hη _ ht hρ
  have h := Shelving.dark_survival (Δ := Δ) (Ω := Ω) (η := η) (b := b) hΓ hβ hκ hp
    (fun t => by
      rw [← silent_apply]
      exact hasDerivAt_noClick _ _ _ _ _ _ _) hT
  simpa only [x, noClick_zero, one_apply_eq_self] using h

/-- Only the two live times incur a background penalty. The return
rate applies throughout the observing sequence, including the gap. -/
theorem shelved_bound {Γ β κ η T G U : ℝ} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hη : η ≤ 1) (Δ Ω b : ℝ) {ρ : Shelving.Mat}
    (hρ : ρ.PosSemidef) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U) :
    Shelving.dark ρ * Real.exp (-κ * (T+G+U) - b * (T+U)) ≤
      pair (Shelving.drive Δ Ω) (Shelving.jumps Γ β κ) 0 η b T G U ρ 0 0 := by
  have hH := Shelving.drive_hermitian Δ Ω
  let J := Shelving.jumps Γ β κ
  have hp := noClick_pos J 0 hH hη b hT hρ
  have hg := posSemidef_evolve hH J hG hp
  have h₁ := shelved_gate hΓ hβ hκ hη Δ Ω b hρ hT
  have h₂ := Shelving.dark_propagate hΓ hβ hκ Δ Ω hp hG
  have h₃ := shelved_gate hΓ hβ hκ hη Δ Ω b hg hU
  rw [pair_empty]
  refine le_trans ?_ (Shelving.dark_le_trace (noClick_pos J 0 hH hη b hU hg))
  rw [show -κ * (T+G+U) - b * (T+U) =
    (-(κ+b)*T + -κ*G) + -(κ+b)*U by ring, Real.exp_add,
    Real.exp_add, ← mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans h₂)
    (Real.exp_pos _).le).trans h₃

/-- Two equal windows of 20 lifetimes each. The atom is freely driven
for another ten lifetimes in the gap. -/
def ordinary (d : ℝ) : ℕ → ℕ → ℝ :=
  pair (drive d 1) (decay 1) () (1/2) (1/100) 20 10 20 (stationary 1 d 1)

/-- The same observation on a stationary atom with a dark state. -/
def shelved (Ω : ℝ) : ℕ → ℕ → ℝ :=
  pair (Shelving.drive (-1/2) Ω) (Shelving.jumps 1 (1/100) (1/100)) 0
    (1/2) (1/100) 20 10 20 (Shelving.stationary 1 (-1/2) Ω (1/100) (1/100))

/-- A numerical bound for two live gates of twenty lifetimes each.
This comparison also applies to subensembles satisfying the same
differential inequality at each instant. -/
theorem gate_comparison :
    (23/15:ℝ)^2 * Real.exp (-(13/100) * (20+20)) < 13/1000 := by
  rw [neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  rw [show (13:ℝ)/100*(20+20) = (↑(5 : ℕ) : ℝ)*1 + (↑(20 : ℕ) : ℝ)*(1/100) by norm_num,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have hx := mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 5)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100+1) (Real.add_one_le_exp (1/100)) 20)
    (by positivity) (by positivity)
  linarith only [hx]

/-- The two-level probability is below 1.3 per cent throughout the
detuning band. The numerical comparison uses only analytic bounds. -/
theorem ordinary_quiet {d : ℝ} (hd : |d + 1/2| ≤ 1/30) :
    ordinary d 0 0 < 13/1000 := by
  have h := pair_bound hd (T := 20) (G := 10) (U := 20) (by norm_num) (by norm_num)
    (by norm_num) (stationary_posSemidef zero_lt_one d 1)
  refine h.trans_lt ?_
  rw [mass, stationary_trace, Complex.one_re, mul_one]
  exact gate_comparison

/-- More than a tenth of the matched shelving records are empty in both
gates, even counting only atoms initially dark that never returned. -/
theorem shelved_quiet {Ω : ℝ} (hΩ : Ω^2 = 25/12) :
    513/5000 < shelved Ω 0 0 := by
  have hb : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine lt_of_lt_of_le ?_ (shelved_bound zero_lt_one hb
    (by norm_num : (0:ℝ) < 1/100) (by norm_num : (1:ℝ)/2 ≤ 1) (-1/2) Ω (1/100)
    (Shelving.stationary_posSemidef zero_lt_one hb (by norm_num) _ _)
    (by norm_num : (0:ℝ) ≤ 20) (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (0:ℝ) ≤ 20))
  rw [(Shelving.benchmark hΩ).2, show -(1/100:ℝ) * (20+10+20) - 1/100 * (20+20) =
    1/10-1 by norm_num, Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)]
  rw [show (1:ℝ)/10 = (↑(10 : ℕ) : ℝ)*(1/100) by norm_num, Real.exp_nat_mul]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100+1)
    (Real.add_one_le_exp (1/100)) 10
  linarith only [Real.exp_one_lt_d9, he]

end
end PhyslibQuantumOptics.Detector
