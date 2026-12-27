/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountResponse
import PhyslibQuantumOptics.Sources.JointCovariance

/-!
# Covariance after photon loss and background counts

## Overview

Inefficiency multiplies the mean signal by η, while background adds
bt in a gate of duration t. For disjoint gates a count from the
independent background adds no covariance. The remaining covariance
is the ideal value times the product of the two efficiencies.

## Key results

* `marked_response` gives the mean-weighted output, including the
  internal state, as an affine function of η and b.
* `covariance_response` gives the detector covariance as a function
  of the ideal covariance, for arbitrary positive input of trace one.
* `covariance_sum` identifies this value with a convergent sum over
  the measured joint distribution.

## Hypotheses

The two gates monitor a single channel. They can have different
efficiencies, different durations and different independent background
rates. The Markovian drive continues through the gap. A reset between
the gates, an event recorded in both gates or correlated detector noise
would change this calculation.
-/

namespace PhyslibQuantumOptics.Detector
open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad Counting intervalIntegral
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

private theorem folded (L : Op) (t s : ℝ) :
    exp ((s : ℂ) • L) * exp (((t-s : ℝ) : ℂ) • L) = exp ((t : ℂ) • L) := by
  let +nondep : NormedAlgebra ℚ (Op) := .restrictScalars ℚ ℂ _
  rw [← exp_add_of_commute (((Commute.refl L).smul_left _).smul_right _), ← add_smul,
    ← Complex.ofReal_add, add_sub_cancel]

private theorem affine (L X : Op) (η b t : ℝ) :
    let A := (η : ℂ) • X + (b : ℂ) • (1 : Op)
    marked (L-A) A t = (η : ℂ) • marked (L-X) X t +
      ((b*t : ℝ) : ℂ) • exp ((t : ℂ) • L) := by
  intro A
  let +nondep : NormedAlgebra ℚ (Op) := .restrictScalars ℚ ℂ _
  unfold marked
  rw [sub_add_cancel, sub_add_cancel]
  let F (u : ℝ) := exp ((u : ℂ) • L) * X * exp (((t-u : ℝ) : ℂ) • L)
  let C := (b : ℂ) • exp ((t : ℂ) • L)
  have h (u : ℝ) :
      exp ((u:ℂ) • L) * A * exp (((t-u:ℝ):ℂ) • L) = (η : ℂ) • F u + C := by
    unfold A F C
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc,
      smul_mul_assoc, folded]
  simp_rw [h]
  rw [integral_add ((show Continuous (fun u => (η : ℂ) • F u) by unfold F; fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, integral_smul, integral_const, sub_zero]
  congr 1
  unfold C
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_mul, mul_comm]

end Affine

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "M" => Matrix ι ι ℂ
local notation "S" => M →L[ℂ] M

/-- State weighted by the recorded count for one gate. -/
def tag (H : M) (J : κ → M) (a : κ) (η b t : ℝ) : S :=
  marked (silent H J a η b) (registered J a η b) t

/-- The gain due to actual photons is scaled by the efficiency. The
other term is the mean background times the unconditional output. -/
theorem marked_response (H : M) (J : κ → M) (a : κ) (η b t : ℝ) :
    tag H J a η b t = (η : ℂ) • tag H J a 1 0 t +
      ((b*t : ℝ) : ℂ) • evolve H J t := by
  have e : registered J a 1 0 = gain (J a) := by
    ext1 ρ
    rw [registered_apply]
    simp [gain, Matrix.mul_assoc]
  simp only [tag, silent, e]
  exact affine _ _ η b t

/-- Product moment less the product of the means with different
settings in the first and second gate. -/
def recordedCov (H : M) (J : κ → M) (a : κ) (η b μ c T G U : ℝ) (ρ : M) : ℝ :=
  mass (tag H J a μ c U (evolve H J G (tag H J a η b T ρ))) -
    mass (tag H J a η b T ρ) * mass (tag H J a μ c U (evolve H J G (evolve H J T ρ)))

/-- The covariance loses a factor for each arm. Additive independent
background drops out of the centred product. -/
theorem covariance_response (H : M) (J : κ → M) (a : κ)
    (η b μ c T G U : ℝ) {ρ : M} (h1 : ρ.trace = 1) :
    recordedCov H J a η b μ c T G U ρ =
      η * μ * recordedCov H J a 1 0 1 0 T G U ρ := by
  unfold recordedCov
  rw [marked_response H J a η b, marked_response H J a μ c]
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, mass, trace_add,
    trace_smul, trace_evolve_of_matrix, h1, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.one_re]
  ring

/-- The measured covariance is obtained by summing the centred
products over every pair of recorded counts. -/
theorem covariance_sum {H : M} (J : κ → M) (a : κ) {η b μ c T G U : ℝ}
    (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
    {ρ : M} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    HasSum (fun p : ℕ × ℕ =>
      joint (countWindow J a hH hη hb hT) (countWindow J a hH hμ hc hU)
        (evolve H J G) ρ p.1 p.2 *
      (p.1 - mass (tag H J a η b T ρ)) *
      (p.2 - mass (tag H J a μ c U (evolve H J G (evolve H J T ρ)))))
      (η * μ * recordedCov H J a 1 0 1 0 T G U ρ) := by
  have h := joint_covariance (A := countWindow J a hH hη hb hT)
    (B := countWindow J a hH hμ hc hU)
    (hasSum_marked (silent H J a η b) (registered J a η b) hT)
    (hasSum_marked (silent H J a μ c) (registered J a μ c) hU)
    (evolve H J G) (fun {_} hσ => posSemidef_evolve hH J hG hσ)
    (trace_evolve_of_matrix H J G) hρ h1
  unfold covariance at h
  rw [countWindow_total] at h
  rw [← covariance_response H J a η b μ c T G U h1]
  exact h

end
end PhyslibQuantumOptics.Detector
