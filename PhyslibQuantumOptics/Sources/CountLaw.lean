/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.RenewalMoments
import PhyslibQuantumOptics.Sources.NoJump
import PhyslibQuantumOptics.Sources.CountWindows

/-!
# An ideal count distribution for a driven two-level atom

## Overview

Start the emitter in its stationary state. Propagate without a jump
until the first emission. After that, every jump leaves the atom in
the ground state. The successive waiting laws determine probabilities
for every count in a finite time interval.

The usual integrated correlation formula for the second factorial
moment follows from these probabilities. It holds even when a further
photon may occur between the two photons being counted.

## Key results

* `count_law` proves nonnegativity and normalisation, then computes
  the mean and second factorial moment as sums over the actual counts.
* `variance_sum` identifies the centred variance with the expression
  used for the finite-window Mandel parameter.
* `mandel_gt_neg_one` rules out a noiseless count at positive intensity.

## Hypotheses

Use the two-level radiative jump model and the Born rule for the
first emission. Each emission resets the emitter with no delay and
the detector counts every photon. The distribution is for a single
window, with no detector background, dead time or jitter.
-/

namespace PhyslibQuantumOptics.Fluorescence
open PhyslibQuantumMechanics.AtomicPhysics Renewal intervalIntegral
open scoped ComplexOrder
noncomputable section

variable {Γ Δ Ω T : ℝ}

/-- Mean number of emissions from the ground state up to time t. -/
def recoveryMean (Γ Δ Ω : ℝ) : ℝ → ℝ :=
  conv (emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) (fun _ => 1)

/-- The unconditioned emission density after a reset includes any
number of intervening events. -/
theorem recovery_emitted (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (t : ℝ) :
    emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground t =
      single Γ Δ Ω * correlation Γ Δ Ω t := by
  have he := excitation_pos hΓ Δ hΩ
  have hg : PhyslibQuantumMechanics.AtomicPhysics.ground = ground := ground_eq
  rw [emitted, hg, jumpRate_eq hΓ.le, correlation_population hΓ Δ hΩ, single_eq,
    scattering, recovery]
  field_simp

private theorem stationary_mean (hΓ : 0 < Γ) (Δ Ω T : ℝ) :
    conv (emitted Γ Δ Ω (stationary Γ Δ Ω)) (fun _ => 1) T = single Γ Δ Ω * T := by
  simp only [conv, emitted, stationary_fixed hΓ, single, rate_jumpRate hΓ, one_mul,
    integral_const, sub_zero, smul_eq_mul, mul_comm]

private theorem stationary_pairs (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (T : ℝ) :
    conv (emitted Γ Δ Ω (stationary Γ Δ Ω)) (fun u => 2 * recoveryMean Γ Δ Ω u) T =
      factorialMoment Γ Δ Ω T := by
  have hr (t : ℝ) : emitted Γ Δ Ω (stationary Γ Δ Ω) t = single Γ Δ Ω := by
    rw [emitted, stationary_fixed hΓ, single, rate_jumpRate hΓ]
  have e := integral_comp_sub_left (a := 0) (b := T) (recoveryMean Γ Δ Ω) T
  simp only [sub_self, sub_zero] at e
  unfold conv factorialMoment
  simp_rw [hr, integral_const_mul, e, recoveryMean, conv, recovery_emitted hΓ Δ hΩ, mul_one,
    integral_const_mul]
  ring

/-- Taking the first two factorial moments of a count law gives the
centred second moment without any interchange of infinite sums. -/
theorem centred {p : ℕ → ℝ} {μ F : ℝ} (hn : HasSum p 1)
    (hm : HasSum (fun n => p n * n) μ)
    (hF : HasSum (fun n => p n * (n * ((n : ℝ) - 1))) F) :
    HasSum (fun n => p n * (n - μ) ^ 2) (F + μ - μ ^ 2) := by
  have h := (hF.add (hm.mul_right (1 - 2 * μ))).add (hn.mul_right (μ ^ 2))
  rw [show F + μ - μ ^ 2 = F + μ * (1 - 2 * μ) + 1 * μ ^ 2 by ring]
  apply h.congr_fun
  intro n
  ring

/-- Probability of n photons in [0,T] starting at stationarity. -/
def photonCount (Γ Δ Ω T : ℝ) (n : ℕ) :=
  count (firstRate Γ Δ Ω (stationary Γ Δ Ω))
    (firstRate Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) n T

/-- A finite observation can miss all the emissions. -/
theorem no_count_bound (hΓ : 0 < Γ) (Δ Ω : ℝ) (hT : 0 ≤ T) :
    Real.exp (-(Γ * T)) ≤ photonCount Γ Δ Ω T 0 := by
  have h1 : (stationary Γ Δ Ω).trace = 1 := density_trace ..
  simp only [photonCount, count, integral_firstRate Γ Δ Ω h1, sub_sub_cancel]
  exact exp_le_survival hΓ Δ Ω (stationary_posSemidef hΓ Δ Ω) h1 hT

private theorem first_wait (hΓ : 0 < Γ) (Δ Ω : ℝ) {ρ : Mat}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) : Waiting (firstRate Γ Δ Ω ρ) :=
  ⟨firstRate_continuous Γ Δ Ω ρ, fun t _ => firstRate_nonneg Γ Δ Ω hρ t,
    fun _ ht => integral_firstRate_lt_one hΓ Δ Ω hρ h1 ht⟩

private theorem step (hΓ : 0 < Γ) (Δ Ω : ℝ) {ρ : Mat} (hρ : ρ.PosSemidef)
    {h : ℝ → ℝ} (hh : Continuous h) (hT : 0 ≤ T) :
    conv (emitted Γ Δ Ω ρ) h T = conv (firstRate Γ Δ Ω ρ)
      (fun u => h u + conv (emitted Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground) h u) T :=
  moment_step (firstRate_continuous Γ Δ Ω ρ)
    (emitted_continuous Γ Δ Ω PhyslibQuantumMechanics.AtomicPhysics.ground)
    hh (fun t _ => emitted_renewal hΓ Δ Ω hρ t) hT

/-- The quantum jump law gives the first moment and the integrated
two-time correlation as its second factorial moment. -/
theorem count_law (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 ≤ T) :
    (∀ n, 0 ≤ photonCount Γ Δ Ω T n) ∧ HasSum (photonCount Γ Δ Ω T) 1 ∧
    HasSum (fun n => photonCount Γ Δ Ω T n * n) (single Γ Δ Ω * T) ∧
    HasSum (fun n => photonCount Γ Δ Ω T n * (n * ((n : ℝ) - 1))) (factorialMoment Γ Δ Ω T) := by
  have hs := stationary_posSemidef hΓ Δ Ω
  have hg := ground_posSemidef
  have hm : Continuous (recoveryMean Γ Δ Ω) :=
    continuous_conv (emitted_continuous Γ Δ Ω _) continuous_const
  have hd : Continuous (fun t => 2 * recoveryMean Γ Δ Ω t) := continuous_const.mul hm
  have hb := continuous_conv (emitted_continuous Γ Δ Ω
    PhyslibQuantumMechanics.AtomicPhysics.ground) hd
  have hl := law (first_wait hΓ Δ Ω hs (density_trace ..))
    (first_wait hΓ Δ Ω hg (density_trace ..)) hm hb
    (fun _ ht => step hΓ Δ Ω hg (continuous_const (y := (1 : ℝ))) ht)
    (fun _ ht => step hΓ Δ Ω hg hd ht) hT
  rw [← stationary_mean hΓ Δ Ω T, ← stationary_pairs hΓ Δ hΩ T,
    step hΓ Δ Ω hs continuous_const hT, step hΓ Δ Ω hs hd hT]
  exact hl

/-- The finite-window Q really is the excess variance per expected count. -/
theorem variance_sum (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    HasSum (fun n => photonCount Γ Δ Ω T n * (n - single Γ Δ Ω * T) ^ 2)
      ((1 + mandel Γ Δ Ω T) * (single Γ Δ Ω * T)) := by
  obtain ⟨_, hn, hm, hF⟩ := count_law hΓ Δ hΩ hT.le
  have hr := single_pos hΓ Δ hΩ
  rw [mandel, add_mul, div_mul_cancel₀ _ (by positivity), one_mul,
    show single Γ Δ Ω * T + (factorialMoment Γ Δ Ω T - (single Γ Δ Ω * T) ^ 2) =
      factorialMoment Γ Δ Ω T + single Γ Δ Ω * T - (single Γ Δ Ω * T) ^ 2 by ring]
  exact centred hn hm hF

/-- Keeping only the zero-count term bounds the Fano factor away from
zero in every finite window of positive mean. -/
theorem fano_lower (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    Real.exp (-(Γ * T)) * (single Γ Δ Ω * T) ≤ 1 + mandel Γ Δ Ω T := by
  have hn := (count_law hΓ Δ hΩ hT.le).1
  have hs := variance_sum hΓ Δ hΩ hT
  have hm := mul_pos (single_pos hΓ Δ hΩ) hT
  have h := hs.summable.le_tsum 0 (fun n _ => mul_nonneg (hn n) (sq_nonneg _))
  rw [hs.tsum_eq, Nat.cast_zero, zero_sub, neg_sq] at h
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right (no_count_bound hΓ Δ Ω hT.le) (sq_nonneg _)).trans h

/-- An ideal count with positive mean cannot be deterministic. -/
theorem mandel_gt_neg_one (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (hT : 0 < T) :
    -1 < mandel Γ Δ Ω T := by
  have hr := single_pos hΓ Δ hΩ
  have h : 0 < 1 + mandel Γ Δ Ω T := lt_of_lt_of_le (by positivity) (fano_lower hΓ Δ hΩ hT)
  linarith

end
end PhyslibQuantumOptics.Fluorescence
