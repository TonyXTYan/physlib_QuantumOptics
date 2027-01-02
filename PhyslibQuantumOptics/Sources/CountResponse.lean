/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.DetectedDynamics
import PhyslibQuantumOptics.Sources.JointWindows
import Mathlib.Tactic.Module

/-!
# The distribution seen by an inefficient photon counter

## Overview

A detector that independently keeps a fraction η of the photons and
adds Poisson counts of rate b changes the counting variable from z to
1−η+ηz and contributes a factor exp(bt(z−1)). Here that rule holds for
the final state as well as for the probabilities. A second observation
can use the state left by the first.

## Key results

* `countWindow` constructs the positive, normalised counting instrument.
* `response` gives the operator generating function at every complex z.
* `generating_pair` and `pair_response` apply the rule to joint counts.
* `missed` expresses the silent state as a weighted sum over the true
  bright counts, including all paths with missed photons.
* `pair_law` gives a joint probability distribution with a free gap.

## Hypotheses

Use the finite Lindblad model of `DetectedDynamics`. The ideal count
refers to one chosen channel. Other channels remain unobserved. The
counter has no memory, saturation, dead time or timing error. During
the gap between gates the atom continues to evolve.
-/

namespace PhyslibQuantumOptics.Detector

open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad Counting
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

omit [CompleteSpace E] in
private theorem mark_branch (D J : Op) (z : ℂ) (n : ℕ) (t : ℝ) :
    branch D (z • J) n t = z^n • branch D J n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [branch_succ, branch_succ, ← intervalIntegral.integral_smul]
    simp only [ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

/-- The series of count-conditioned state maps converges in operator
norm for every complex counting variable. -/
theorem generating (D J : Op) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => z^n • branch D J n t) (exp ((t : ℂ) • (D + z • J))) := by
  simpa only [mark_branch] using hasSum_branch D (z • J) ht

omit [CompleteSpace E] in
private theorem two_scales (A B F : Op) (z w : ℂ) :
    (w • B) * F * (z • A) = (z*w) • (B * F * A) := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm w z]

private theorem summable_norm_generating (D J : Op) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n => ‖z^n • branch D J n t‖ := by
  obtain ⟨b, hb, h⟩ := branch_majorant D (z • J) ht
  exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [← mark_branch]
    exact h n t ⟨ht, le_rfl⟩

private theorem product_series {R : Type*} [NormedRing R] [CompleteSpace R]
    (F : R) {f g : ℕ → R} (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    HasSum (fun p : ℕ × ℕ => g p.2 * F * f p.1) ((∑' n, g n) * F * ∑' n, f n) := by
  have hs : Summable fun n => ‖g n * F‖ :=
    (hg.mul_right ‖F‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_mul_le _ _)
  apply (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
  exact (hg.of_norm.hasSum.mul_right F).mul hf.of_norm.hasSum
    (summable_mul_of_summable_norm hs hf)

private theorem series_pair (D J L K F : Op) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (z w : ℂ) :
    HasSum (fun p : ℕ × ℕ => (z^p.1*w^p.2) •
      (branch L K p.2 u * F * branch D J p.1 t))
      ((∑' m, w^m • branch L K m u) * F * ∑' n, z^n • branch D J n t) := by
  simpa only [two_scales] using product_series F
    (summable_norm_generating D J z ht) (summable_norm_generating L K w hu)

private theorem exp_scalar (A : Op) (u : ℂ) :
    exp (u • (1 : Op) + A) = Complex.exp u • exp A := by
  let +nondep : NormedAlgebra ℚ (Op) := .restrictScalars ℚ ℂ _
  rw [exp_add_of_commute ((Commute.one_left _).smul_left _),
    ← Algebra.algebraMap_eq_smul_one, ← map_exp (algebraMap ℂ (Op)) (continuous_algebraMap ℂ (Op)),
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private theorem response_exp (L A : Op) (η b z t : ℂ) :
    exp (t • (L - (η • A + b • (1 : Op)) + z • (η • A + b • (1 : Op)))) =
      Complex.exp (t*b*(z-1)) • exp (t • (L - A + (1-η+η*z) • A)) := by
  rw [← exp_scalar]
  congr 1
  module

end Series

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "M" => Matrix ι ι ℂ
local notation "S" => M →L[ℂ] M

variable {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ)
  {η b T G U : ℝ}

/-- The state map for each possible number of registered events. -/
def counts (H : M) (J : κ → M) (a : κ) (η b T : ℝ) (n : ℕ) : S :=
  branch (silent H J a η b) (registered J a η b) n T

/-- Record probabilities come from a count instrument with positive
outputs, a convergent operator series and a trace-preserving total. -/
def countWindow (J : κ → M) (a : κ) (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hT : 0 ≤ T) : Window ι :=
  window (silent H J a η b) (registered J a η b) hT
    (fun _ ht {_} hρ => noClick_pos J a hH hη.2 b ht hρ)
    (fun {_} hρ => (registered_cp J a hη.1 hb).IsPositive hρ)
    (fun ρ => by rw [split]; exact trace_evolve_of_matrix H J T ρ)

/-- Forgetting the readout leaves the original atom dynamics. -/
theorem countWindow_total (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hT : 0 ≤ T) : (countWindow J a hH hη hb hT).total = evolve H J T := by
  change exp ((T : ℂ) • (silent H J a η b + registered J a η b)) = _
  rw [split]
  rfl

/-- A sum of the state maps weighted by powers of z. -/
def generatingMap (H : M) (J : κ → M) (a : κ) (η b T : ℝ) (z : ℂ) : S :=
  ∑' n, z^n • counts H J a η b T n

/-- Independent thinning and the extra Poisson factor, before taking
the trace. The equality is uniform in the initial state. -/
theorem response (H : M) (η b : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    generatingMap H J a η b t z = Complex.exp ((t : ℂ)*b*(z-1)) •
      generatingMap H J a 1 0 t (1-η+η*z) := by
  unfold generatingMap counts
  rw [(generating _ _ _ ht).tsum_eq, (generating _ _ _ ht).tsum_eq]
  have e : registered J a 1 0 = gain (J a) := by
    ext1 ρ
    rw [registered_apply]
    simp [gain, Matrix.mul_assoc]
  simp only [silent, e]
  exact response_exp (generator H J) (gain (J a)) η b z t

/-- A generating function in the two gate variables. Retaining the
state between gates allows correlations at arbitrary separation. -/
def pairMap (H : M) (J : κ → M) (a : κ) (η b μ c T G U : ℝ) (z w : ℂ) : S :=
  generatingMap H J a μ c U w * evolve H J G * generatingMap H J a η b T z

/-- Convergence of the two-variable series in operator norm, with the
first index denoting the earlier gate. -/
theorem generating_pair (H : M) (η b μ c G : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (z w : ℂ) :
    HasSum (fun p : ℕ × ℕ => (z^p.1*w^p.2) •
      (counts H J a μ c U p.2 * evolve H J G * counts H J a η b T p.1))
      (pairMap H J a η b μ c T G U z w) := by
  exact series_pair _ _ _ _ _ hT hU z w

/-- Independent thinning and independent backgrounds transform the
two counting variables separately, even when the gates are correlated. -/
theorem pair_response (H : M) (η b μ c G : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (z w : ℂ) :
    pairMap H J a η b μ c T G U z w =
      Complex.exp ((T:ℂ)*b*(z-1) + (U:ℂ)*c*(w-1)) •
        pairMap H J a 1 0 1 0 T G U (1-η+η*z) (1-μ+μ*w) := by
  unfold pairMap
  rw [response J a H μ c hU, response J a H η b hT, Complex.exp_add,
    two_scales]

/-- Absence of a detector click includes the true zero-count branch
and every positive count missed by the detector. -/
theorem missed (H : M) (η b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => ((Real.exp (-b*t) : ℂ) * (1-(η : ℂ))^n) • counts H J a 1 0 t n)
      (noClick H J a η b t) := by
  have e := response J a H η b ht 0
  have h := (generating (silent H J a 1 0) (registered J a 1 0) (1-η : ℂ) ht).const_smul
    (Real.exp (-b*t) : ℂ)
  unfold generatingMap counts at e
  rw [(generating _ _ _ ht).tsum_eq, (generating _ _ _ ht).tsum_eq,
    show (t : ℂ)*b*(0-1) = ((-b*t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, mul_zero, add_zero] at e
  simp only [noClick, counts, zero_smul, add_zero] at e ⊢
  rw [e]
  simpa only [smul_smul] using h

/-- The two observed counts with the same driving field through the gap. -/
def pair (H : M) (J : κ → M) (a : κ) (η b T G U : ℝ) (ρ : M) (n m : ℕ) : ℝ :=
  mass (counts H J a η b U m (evolve H J G (counts H J a η b T n ρ)))

/-- Positive weights summing to one over the two recorded counts. -/
theorem pair_law (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
    {ρ : M} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    (∀ n m, 0 ≤ pair H J a η b T G U ρ n m) ∧
      HasSum (fun p : ℕ × ℕ => pair H J a η b T G U ρ p.1 p.2) 1 :=
  joint_law (countWindow J a hH hη hb hT) (countWindow J a hH hη hb hU)
    (evolve H J G) (fun {_} hσ => posSemidef_evolve hH J hG hσ)
    (trace_evolve_of_matrix H J G) hρ h1

/-- Two empty windows propagate the unnormalised state through both
gates and the intervening unobserved gap. -/
theorem pair_empty (H : M) (η b T G U : ℝ) (ρ : M) :
    pair H J a η b T G U ρ 0 0 =
      mass (noClick H J a η b U (evolve H J G (noClick H J a η b T ρ))) := rfl

end
end PhyslibQuantumOptics.Detector
