/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom
import PhyslibQuantumMechanics.AtomicPhysics.Transient
import PhyslibQuantumOptics.Sources.FluorescenceReadout
import PhyslibQuantumOptics.Sources.PhotonSequence

/-!
# Counting photons from a driven atom

## Overview

Use the same Hamiltonian and radiative jump for the count rate,
the stationary state and the recovery after a count. The atom starts
in its stationary state. Given a count, the normalised state becomes
the ground state. All subsequent jumps are included in the evolution.

## Key results

* `single_eq` gives the photon rate for any detuning.
* `correlation_zero` and `correlation_limit` show perfect antibunching
  at zero delay and recovery of the uncorrelated value at long delay.
* `correlation_resonant` identifies the full analytic curve, including
  critical damping, with the matrix exponential on resonance.
* `sequence_resonant` gives every order as a product over successive delays.
* `surplus_bound` controls the integral of the conditional excess rate
  at every detuning.

## Hypotheses

Use a stationary two-level emitter, positive population decay rate Γ,
real nonzero Rabi frequency Ω, drive minus atomic detuning Δ, a single
radiative channel and the photon-counting regression rule of
`Fluorescence`. Only forward evolution describes a physical delay.
-/

namespace PhyslibQuantumOptics.Fluorescence
open PhyslibQuantumMechanics.AtomicPhysics Filter Topology
open scoped ComplexOrder
noncomputable section

variable {Γ Δ Ω : ℝ}

/-- Mean ideal detection rate. -/
def single (Γ Δ Ω : ℝ) := rate Γ (stationary Γ Δ Ω)

/-- Normalised ordered coincidence density at nonnegative delay. -/
def correlation (Γ Δ Ω : ℝ) := g2 Γ (stationary Γ Δ Ω) (propagate Γ Δ Ω)

/-- The ideal mean signal equals the stationary scattering rate. -/
theorem single_eq (Γ Δ Ω : ℝ) : single Γ Δ Ω = scattering Γ Δ Ω := by
  rw [single, rate_eq, stationary_ee, Complex.ofReal_re, scattering]

/-- A nonzero drive and a positive linewidth give a positive normalisation. -/
theorem single_pos (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) : 0 < single Γ Δ Ω := by
  rw [single_eq, scattering]
  exact mul_pos hΓ (excitation_pos hΓ Δ hΩ)

/-- Counting and dynamics use exactly the same jump. -/
theorem rate_jumpRate (hΓ : 0 < Γ) (ρ : State) : rate Γ ρ = jumpRate Γ ρ := by
  rw [rate_eq, jumpRate_eq hΓ.le, population]

/-- After a detection the atom starts in its ground state. -/
def recovery (Γ Δ Ω t : ℝ) := propagate Γ Δ Ω t ground

/-- The reset state follows the optical Bloch equations without conditioning on further clicks. -/
theorem recovery_bloch (hΓ : 0 < Γ) (Δ Ω : ℝ) :
    Bloch Γ Δ Ω (fun t => xCoord (recovery Γ Δ Ω t))
      (fun t => yCoord (recovery Γ Δ Ω t)) (fun t => population (recovery Γ Δ Ω t)) := by
  have hg : ground = PhyslibQuantumMechanics.AtomicPhysics.ground := ground_eq.symm
  rw [show recovery Γ Δ Ω = fun t => propagate Γ Δ Ω t
    PhyslibQuantumMechanics.AtomicPhysics.ground by simp [funext_iff, recovery, hg]]
  exact bloch_evolve hΓ.le Δ Ω ground_posSemidef.isHermitian (density_trace 0 0 0)

/-- The ideal correlation is the excited population relative to its stationary value. -/
theorem correlation_population (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (t : ℝ) :
    correlation Γ Δ Ω t = population (recovery Γ Δ Ω t) / excitation Γ Δ Ω := by
  have hp : 0 < (stationary Γ Δ Ω 1 1).re := by
    rw [stationary_ee, Complex.ofReal_re]
    exact excitation_pos hΓ Δ hΩ
  rw [correlation, g2_eq hΓ hp (by simp) (propagate_smul Γ Δ Ω), stationary_ee,
    Complex.ofReal_re]
  rfl

/-- A second photon cannot be emitted immediately after the first. -/
theorem correlation_zero (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    correlation Γ Δ Ω 0 = 0 := by
  rw [correlation_population hΓ Δ hΩ]
  simp [population, recovery, ground]

/-- The atom forgets the reset at every detuning. -/
theorem correlation_limit (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
    Tendsto (correlation Γ Δ Ω) atTop (𝓝 1) := by
  rw [funext (correlation_population hΓ Δ hΩ)]
  have h := ((recovery_bloch hΓ Δ Ω).relaxes hΓ).2.2.div_const (excitation Γ Δ Ω)
  rwa [div_self (excitation_pos hΓ Δ hΩ).ne'] at h

/-- The exact open-system dynamics meet the resonance equations from the reset. -/
theorem recovery_resonant (hΓ : 0 < Γ) (Ω : ℝ) :
    Resonant Γ Ω (fun t => population (recovery Γ 0 Ω t))
      (fun t => yCoord (recovery Γ 0 Ω t)) := by
  have h := recovery_bloch hΓ 0 Ω
  refine ⟨?_, ?_, h.dp, ?_⟩
  · simp [population, recovery, ground]
  · simp [yCoord, recovery, ground]
  · simpa using h.dy

/-- On resonance, the analytic damped Rabi curve is the ideal correlation. -/
theorem correlation_resonant (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (t : ℝ) :
    correlation Γ 0 Ω t = curve Γ Ω t := by
  exact g2_resonant hΓ hΩ (by rw [stationary_ee, Complex.ofReal_re]; simp [excitation, width]) (by simp)
    (propagate_smul Γ 0 Ω) (recovery_resonant hΓ Ω) t

/-- Excess expected photons in the next T units of time following a count,
relative to the unconditional stationary rate. -/
def surplus (Γ Δ Ω T : ℝ) :=
  ∫ t in (0 : ℝ)..T, single Γ Δ Ω * (correlation Γ Δ Ω t - 1)

/-- The conditional excess is the integral of the departure from the steady jump rate. -/
theorem surplus_eq (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (T : ℝ) :
    surplus Γ Δ Ω T =
      ∫ t in (0 : ℝ)..T, Γ * population (recovery Γ Δ Ω t) - scattering Γ Δ Ω := by
  have hp := excitation_pos hΓ Δ hΩ
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [single_eq, correlation_population hΓ Δ hΩ, scattering]
  field_simp

/-- The conditional excess approaches a signed offset with a uniform exponential remainder. -/
theorem surplus_bound (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    |surplus Γ Δ Ω T - excess Γ Δ Ω| ≤ Real.exp (-(Γ * T) / 2) / 2 := by
  rw [surplus_eq hΓ Δ hΩ]
  apply (recovery_bloch hΓ Δ Ω).ground_excess_bound hΓ _ _ _ hT <;>
    simp [xCoord, yCoord, population, recovery, ground]

open MeasureTheory in
/-- The detector example for the actual matrix evolution, with any timing law
whose root mean square error is at most 1/5 in inverse-linewidth units. -/
theorem driven_readout {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Integrable (fun t => t ^ 2) μ) (hb : (∫ t, t ^ 2 ∂μ) ≤ 1 / 25) :
    9 / 25 ≤ exampleCounters.readout 1 (stationary 1 0 1) (propagate 1 0 1) μ ∧
      exampleCounters.readout 1 (stationary 1 0 1) (propagate 1 0 1) μ ≤ 237 / 625 := by
  apply example_readout _ (correlation_resonant zero_lt_one one_ne_zero) hm hb
  rw [rate_eq, stationary_ee, Complex.ofReal_re]
  norm_num [excitation, width]

/-- Positivity follows from the channel acting on the reset state. -/
theorem correlation_nonneg (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ correlation Γ Δ Ω t := by
  rw [correlation_population hΓ Δ hΩ, recovery,
    show ground = PhyslibQuantumMechanics.AtomicPhysics.ground from ground_eq.symm]
  exact div_nonneg (population_bounds Γ Δ Ω ht ground_posSemidef (density_trace 0 0 0)).1
    (excitation_pos hΓ Δ hΩ).le

/-- All orders for a single emitter, at arbitrary detuning. -/
theorem sequence_eq (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (lags : List ℝ) :
    gN Γ (stationary Γ Δ Ω) (propagate Γ Δ Ω) lags =
      (lags.map (correlation Γ Δ Ω)).prod := by
  apply gN_eq hΓ _ _ (propagate_smul Γ Δ Ω)
  · intro t _
    have hg : ground = PhyslibQuantumMechanics.AtomicPhysics.ground := ground_eq.symm
    rw [hg]
    have h := PhyslibQuantumMechanics.Lindblad.isHermitian_evolve
      (drive_hermitian Δ Ω) (decay Γ) t ground_posSemidef.isHermitian
    exact Complex.conj_eq_iff_im.mp (h.apply 1 1)
  · rw [stationary_ee, Complex.ofReal_re]
    exact excitation_pos hΓ Δ hΩ
  · simp

/-- Closed form on resonance, including any sequence with a zero gap. -/
theorem sequence_resonant (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (lags : List ℝ) :
    gN Γ (stationary Γ 0 Ω) (propagate Γ 0 Ω) lags = (lags.map (curve Γ Ω)).prod := by
  rw [sequence_eq hΓ 0 hΩ, funext (correlation_resonant hΓ hΩ)]

end
end PhyslibQuantumOptics.Fluorescence
