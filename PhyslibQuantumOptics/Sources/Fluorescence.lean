/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibQuantumOptics.Sources.ResonanceBounds
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Photon antibunching from a single two-level atom

## Overview

For a stationary emitter with state ρ, the ideal mean count rate is
`I = Re Tr(Jρ)`. The normally ordered pair density at delay `t ≥ 0`
is modelled by `Re Tr(J E(t) Jρ)`. The physical input is the photon-counting
regression rule, including unconditional evolution `E(t)` between the two
counts. Other emissions can occur in between. At zero delay the counted jump
has acted twice with no time for re-excitation.

## Key results

* `jump_eq` gives the photon reset map from the lowering operator.
* `g2_zero` and `g2_eq` give zero coincidence at zero delay and the
  population ratio at any delay, including off resonance.
* `g2_resonant` derives the entire resonance fluorescence correlation from
  the resonant Bloch equations. `g2_resonant_tendsto_one` gives its limit.

## Hypotheses

Use a single radiative transition with rate Γ and no other counted channel.
The regression rule defines the assumed pair density. It does not follow from
single-time state evolution alone. The ratio needs positive intensity.
The resonant formula uses stationary population `Ω²/(Γ²+2Ω²)`, real nonzero
drive Ω and the Bloch equations from a ground-state start. The zero-delay
statement needs only identity evolution at zero time.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence

open Matrix Filter
open scoped Topology
noncomputable section

/-- Matrix in the basis `(ground, excited)`. A jump can leave it unnormalised. -/
abbrev State := Matrix (Fin 2) (Fin 2) ℂ

/-- The ground-state projector. -/
def ground : State := !![1, 0; 0, 0]

/-- The jump operator `√Γ |g⟩⟨e|`. -/
def lowering (Γ : ℝ) : State := !![0, (Real.sqrt Γ : ℂ); 0, 0]

/-- Unnormalised state immediately after counting a photon. -/
def jump (Γ : ℝ) (ρ : State) : State := (Γ * ρ 1 1 : ℂ) • ground

/-- Single photon count rate. -/
def rate (Γ : ℝ) (ρ : State) : ℝ := (jump Γ ρ).trace.re

/-- Ideal normalised second-order correlation under photon-counting
regression. For a stationary input with positive intensity, the denominator
is the product of the two single rates. -/
def g2 (Γ : ℝ) (ρ : State) (E : ℝ → State → State) (t : ℝ) : ℝ :=
  (jump Γ (E t (jump Γ ρ))).trace.re / (jump Γ ρ).trace.re ^ 2

variable {Γ Ω : ℝ} {ρ : State} {E : ℝ → State → State} {y : ℝ → ℝ}

/-- Applying the lowering operator on both sides resets the atom to the
ground state, weighted by the instantaneous emission rate. -/
theorem jump_eq (hΓ : 0 ≤ Γ) (ρ : State) :
    lowering Γ * ρ * (lowering Γ)ᴴ = jump Γ ρ := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [lowering, jump, ground, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  have h : (Real.sqrt Γ : ℂ) ^ 2 = Γ := by
    exact_mod_cast Real.sq_sqrt hΓ
  linear_combination ρ 1 1 * h

/-- Count rate equals spontaneous decay rate times excited population. -/
theorem rate_eq (Γ : ℝ) (ρ : State) : rate Γ ρ = Γ * (ρ 1 1).re := by
  simp [rate, jump, ground, Matrix.trace_fin_two]

/-- Two successive emissions with no intervening evolution have zero weight. -/
theorem jump_jump (Γ : ℝ) (ρ : State) : jump Γ (jump Γ ρ) = 0 := by
  simp [jump, ground]

/-- **Photon antibunching at zero delay.** The physical interpretation
requires nonzero intensity. The unnormalised numerator already vanishes. -/
theorem g2_zero (h0 : ∀ A, E 0 A = A) : g2 Γ ρ E 0 = 0 := by
  simp [g2, h0, jump_jump]

/-- Reset and homogeneity turn the ordered pair density into the
population at delay `t` divided by the stationary population. -/
theorem g2_eq (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A) (t : ℝ) :
    g2 Γ ρ E t = (E t ground 1 1).re / (ρ 1 1).re := by
  change rate Γ (E t (jump Γ ρ)) / rate Γ ρ ^ 2 = _
  rw [rate_eq, rate_eq, jump, hE, Matrix.smul_apply, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hi, mul_zero, zero_mul, sub_zero, add_zero]
  field_simp

/-- **Resonance fluorescence.** With nonzero drive the measured ideal
correlation is exactly the damped Bloch recovery curve. -/
theorem g2_resonant (hΓ : 0 < Γ) (hΩ : Ω ≠ 0)
    (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (h : Resonant Γ Ω (fun t => (E t ground 1 1).re) y) (t : ℝ) :
    g2 Γ ρ E t = curve Γ Ω t := by
  have hpos : 0 < (ρ 1 1).re := by rw [hp]; positivity
  rw [g2_eq hΓ hpos hi hE, div_eq_iff hpos.ne', hp, mul_comm]
  exact h.population hΓ t

/-- At large delay the ordered pair density returns to the squared single rate. -/
theorem g2_resonant_tendsto_one (hΓ : 0 < Γ) (hΩ : Ω ≠ 0)
    (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (h : Resonant Γ Ω (fun t => (E t ground 1 1).re) y) :
    Tendsto (g2 Γ ρ E) atTop (𝓝 1) := by
  rw [funext (g2_resonant hΓ hΩ hp hi hE h)]
  exact curve_tendsto_one hΓ Ω

end
end PhyslibQuantumOptics.Fluorescence
