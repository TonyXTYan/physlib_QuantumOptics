/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibQuantumOptics.Sources.Fluorescence

/-!
# Counting any number of photons from one emitter

## Overview

Specify `n` observation times in increasing order by the `n − 1` delays
between adjacent observations. After each photon the two-level atom
returns to the same ground state, whatever its state just before the
count. The remaining dependence on the previous counts is a scalar weight.
This gives a product of pair correlations for the full normalised moment.

## Key results

* `gN_eq` factors the correlation into one factor per delay, also off resonance.
* `gN_zero` gives zero weight to coincident observations.
* `gN_resonant` inserts the analytic damped response at every delay.
* `gN_resonant_zero_iff` rules out any other zeros on resonance.

## Hypotheses

The photon-counting regression assumption extends to all observation times.
Use one transition, stationary positive intensity and unconditional evolution
between counts. Other photons may be emitted in between. The formula gives normally
ordered moments. Waiting-time densities would require conditioning on no
intervening emission.
The factorisation requires homogeneity and real excited populations after a
ground-state start at the specified delays. Physical delays are nonnegative.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence

open Matrix
noncomputable section

/-- Starting immediately after a count, advance by each specified delay
and apply the jump again. Keep the unnormalised weight. -/
def sequenceState (Γ : ℝ) (E : ℝ → State → State) (A : State) : List ℝ → State
  | [] => A
  | t :: ts => sequenceState Γ E (jump Γ (E t A)) ts

/-- Normalised moment of order `lags.length + 1` for a stationary source.
The first jump happens at time zero. -/
def gN (Γ : ℝ) (ρ : State) (E : ℝ → State → State) (lags : List ℝ) : ℝ :=
  (sequenceState Γ E (jump Γ ρ) lags).trace.re / rate Γ ρ ^ (lags.length + 1)

variable {Γ Ω : ℝ} {ρ : State} {E : ℝ → State → State} {y : ℝ → ℝ}

private lemma jump_smul (Γ : ℝ) (c : ℂ) (A : State) :
    jump Γ (c • A) = c • jump Γ A := by
  simp only [jump, Matrix.smul_apply, smul_eq_mul, smul_smul]
  rw [mul_left_comm]

private lemma sequence_smul (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (Γ : ℝ) (c : ℂ) (A : State) (lags : List ℝ) :
    sequenceState Γ E (c • A) lags = c • sequenceState Γ E A lags := by
  induction lags generalizing A with
  | nil => rfl
  | cons t ts ih => rw [sequenceState, sequenceState, hE, jump_smul, ih]

private lemma double_jump (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (t : ℝ) (hr : (E t ground 1 1).im = 0) :
    jump Γ (E t (jump Γ ρ)) = (rate Γ (E t ground) : ℂ) • jump Γ ρ := by
  have he : ((E t ground 1 1).re : ℂ) = E t ground 1 1 := by
    apply Complex.ext <;> simp [hr]
  rw [show jump Γ ρ = (Γ * ρ 1 1 : ℂ) • ground from rfl, hE, jump_smul]
  simp only [jump, rate_eq, Complex.ofReal_mul, he, smul_smul]
  rw [mul_comm]

/-- For two observations this is the ordinary pair correlation. -/
theorem gN_pair (Γ : ℝ) (ρ : State) (E : ℝ → State → State) (t : ℝ) :
    gN Γ ρ E [t] = g2 Γ ρ E t := rfl

/-- **Photon correlations of all orders** factor over the successive
observation delays for an emitter with one reset state. -/
theorem gN_eq (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (lags : List ℝ) (hr : ∀ t ∈ lags, (E t ground 1 1).im = 0) :
    gN Γ ρ E lags = (lags.map (g2 Γ ρ E)).prod := by
  induction lags with
  | nil =>
    have hI : 0 < rate Γ ρ := by rw [rate_eq]; positivity
    simp [gN, sequenceState, ← show rate Γ ρ = (jump Γ ρ).trace.re from rfl, hI.ne']
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, ← ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)),
      g2_eq hΓ hp hi hE, gN, gN, sequenceState, double_jump hE t (hr t (by simp)),
      sequence_smul hE, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, rate_eq, rate_eq, List.length_cons, pow_succ]
    field_simp

/-- A zero delay between two specified observations kills the whole moment. -/
theorem gN_zero (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
    (h0 : ∀ A, E 0 A = A)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (lags : List ℝ) (hr : ∀ t ∈ lags, (E t ground 1 1).im = 0) (hz : 0 ∈ lags) :
    gN Γ ρ E lags = 0 := by
  rw [gN_eq hΓ hp hi hE lags hr]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨0, hz, g2_zero h0⟩)

/-- The full resonant moment is the product of the explicit Bloch curves. -/
theorem gN_resonant (hΓ : 0 < Γ) (hΩ : Ω ≠ 0)
    (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (h : Resonant Γ Ω (fun t => (E t ground 1 1).re) y)
    (lags : List ℝ) (hr : ∀ t ∈ lags, (E t ground 1 1).im = 0) :
    gN Γ ρ E lags = (lags.map (curve Γ Ω)).prod := by
  have hpos : 0 < (ρ 1 1).re := by rw [hp]; positivity
  rw [gN_eq hΓ hpos hi hE lags hr, funext (g2_resonant hΓ hΩ hp hi hE h)]

/-- With nonzero resonant drive and nonnegative delays, the only vanishing
moments are those with two observations at the same time. -/
theorem gN_resonant_zero_iff (hΓ : 0 < Γ) (hΩ : Ω ≠ 0)
    (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) (hi : (ρ 1 1).im = 0)
    (hE : ∀ t (c : ℂ) (A : State), E t (c • A) = c • E t A)
    (h : Resonant Γ Ω (fun t => (E t ground 1 1).re) y)
    (lags : List ℝ) (hr : ∀ t ∈ lags, (E t ground 1 1).im = 0)
    (ht : ∀ t ∈ lags, 0 ≤ t) : gN Γ ρ E lags = 0 ↔ 0 ∈ lags := by
  rw [gN_resonant hΓ hΩ hp hi hE h lags hr, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · rintro ⟨t, hmem, hz⟩
    rcases (ht t hmem).eq_or_lt with he | hpos
    · exact he.symm ▸ hmem
    · exact ((curve_pos hΓ Ω hpos).ne' hz).elim
  · exact fun hz => ⟨0, hz, curve_zero Γ Ω⟩

end
end PhyslibQuantumOptics.Fluorescence
