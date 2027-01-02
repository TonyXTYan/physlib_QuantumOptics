/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Dynamics.LindbladChannel

/-!
# A counter with finite efficiency and independent background

## Overview

Monitor one radiative channel of a finite atom. A fraction η of its
jumps is recorded. Missed jumps still reset the atom. The other channels
remain unobserved. A background count of rate b leaves the state alone.

## Key results

* `split` recovers the unconditional master equation on forgetting the record.
* `noClick_cp` and `registered_cp` give completely positive maps for the
  unnormalised no-click state and the registered gain.
* `hasDerivAt_survival` gives the loss of probability per unit time.
* `countedRate` separates the bright photons and the independent background.

## Hypotheses

Use a constant Hermitian Hamiltonian in frequency units, a fixed finite
family of Markovian jumps and a counter with no dead time. Independent
thinning and Poisson background are the detector model. The state is
conditioned on the absence of a record, without renormalisation.
-/

namespace PhyslibQuantumOptics.Detector

open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "M" => Matrix ι ι ℂ
local notation "S" => M →L[ℂ] M

/-- The gain from a single jump operator. -/
def gain (A : M) : S := ContinuousLinearMap.mulLeftRight ℂ M A Aᴴ

/-- The monitored channel contributes with weight η. A background event
leaves the state unchanged. -/
def registered (J : κ → M) (a : κ) (η b : ℝ) : S :=
  (η : ℂ) • gain (J a) + (b : ℂ) • (1 : S)

/-- Generator between registered events. -/
def silent (H : M) (J : κ → M) (a : κ) (η b : ℝ) : S :=
  generator H J - registered J a η b

/-- Unnormalised propagation conditional on no registered event. -/
def noClick (H : M) (J : κ → M) (a : κ) (η b t : ℝ) : S :=
  exp ((t : ℂ) • silent H J a η b)

/-- Real probability mass for a positive matrix. -/
def mass (ρ : M) : ℝ := ρ.trace.re

/-- Expected registered intensity at a given unnormalised state. -/
def countedRate (J : κ → M) (a : κ) (η b : ℝ) (ρ : M) : ℝ :=
  η * mass (J a * ρ * (J a)ᴴ) + b * mass ρ

variable (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b : ℝ)

/-- Recovering every radiative gain restores the original dynamics. -/
theorem split : silent H J a η b + registered J a η b = generator H J := by
  exact sub_add_cancel _ _

omit [Fintype κ] in
/-- The positive contributions to a recorded click. -/
theorem registered_apply (ρ : M) :
    registered J a η b ρ = (η : ℂ) • (J a * ρ * (J a)ᴴ) + (b : ℂ) • ρ := by
  simp [registered, gain, Matrix.mul_assoc]

/-- The gain that was lost to the record has been subtracted exactly once. -/
theorem silent_apply (ρ : M) :
    silent H J a η b ρ = generator H J ρ -
      (η : ℂ) • (J a * ρ * (J a)ᴴ) - (b : ℂ) • ρ := by
  rw [silent, _root_.sub_apply, registered_apply, sub_add_eq_sub_sub]

omit [Fintype κ] in
/-- The intensity is the trace of the registered gain. -/
theorem mass_registered (ρ : M) :
    mass (registered J a η b ρ) = countedRate J a η b ρ := by
  simp [countedRate, mass, registered_apply, trace_smul, Complex.mul_re]

/-- The rate at which the conditional trace decreases. -/
theorem mass_silent (ρ : M) :
    mass (silent H J a η b ρ) = -countedRate J a η b ρ := by
  rw [← mass_registered, silent, _root_.sub_apply]
  simp [mass, trace_generator]

private theorem zero_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →L[ℂ] E) : exp (((0 : ℝ) : ℂ) • D) = 1 := by simp

/-- Conditional propagation begins at the supplied state. -/
@[simp] theorem noClick_zero : noClick H J a η b 0 = 1 := by
  exact zero_exp (silent H J a η b)

private theorem exp_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) (ρ : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((u : ℂ) • D) ρ) (D (exp ((t : ℂ) • D) ρ)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) D (t : ℂ)
  have e := (ContinuousLinearMap.apply ℂ E ρ).hasFDerivAt.comp_hasDerivAt (t : ℂ) h
  exact PhyslibQuantumMechanics.Dynamics.hasDerivAt_comp_ofReal e

/-- Between recorded events the state satisfies the monitored equation. -/
theorem hasDerivAt_noClick (ρ : M) (t : ℝ) :
    HasDerivAt (fun s => noClick H J a η b s ρ)
      (silent H J a η b (noClick H J a η b t ρ)) t := by
  exact exp_derivative (silent H J a η b) ρ t

/-- Loss of survival probability equals the rate of the first record. -/
theorem hasDerivAt_survival (ρ : M) (t : ℝ) :
    HasDerivAt (fun s => mass (noClick H J a η b s ρ))
      (-countedRate J a η b (noClick H J a η b t ρ)) t := by
  let L := Complex.reCLM.comp ((traceLinearMap ι ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
  rw [← mass_silent H]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_noClick H J a η b ρ t)

variable {H η b}

omit [Fintype κ] in
/-- The gain for a count is completely positive. -/
theorem registered_cp (hη : 0 ≤ η) (hb : 0 ≤ b) :
    MatrixMap.IsCompletelyPositive (registered J a η b).toLinearMap := by
  have hA : MatrixMap.IsCompletelyPositive (gain (J a)).toLinearMap :=
    MatrixMap.conj_isCompletelyPositive _
  have hI : MatrixMap.IsCompletelyPositive (1 : S).toLinearMap :=
    MatrixMap.IsCompletelyPositive.id
  exact (hA.smul (show (0 : ℂ) ≤ η from ⟨hη, rfl⟩)).add
    (hI.smul (show (0 : ℂ) ≤ b from ⟨hb, rfl⟩))

/-- The unobserved jumps and the missed fraction of the observed one
both make positive contributions. -/
private theorem missed_cp (hη : η ≤ 1) :
    MatrixMap.IsCompletelyPositive
      ((∑ k, gain (J k)) - (η : ℂ) • gain (J a)).toLinearMap := by
  classical
  have aux (s : Finset κ) : MatrixMap.IsCompletelyPositive
      (∑ k ∈ s, gain (J k)).toLinearMap := by
    induction s using Finset.induction_on with
    | empty => simpa using (MatrixMap.IsCompletelyPositive.zero ι ι)
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have h : MatrixMap.IsCompletelyPositive (gain (J k)).toLinearMap :=
        MatrixMap.conj_isCompletelyPositive _
      exact h.add ih
  have ha : MatrixMap.IsCompletelyPositive (gain (J a)).toLinearMap :=
    MatrixMap.conj_isCompletelyPositive _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_comm, add_sub_assoc,
    show gain (J a) - (η : ℂ) • gain (J a) =
      (1 - (η : ℂ)) • gain (J a) by
        ext1 ρ
        simp only [_root_.sub_apply, _root_.smul_apply, sub_smul, one_smul]]
  exact (aux _).add (ha.smul (sub_nonneg.mpr (show (η : ℂ) ≤ 1 from ⟨hη, rfl⟩)))

/-- No recorded photon does not exclude unobserved jumps. The missed
fraction is retained in the gain and the background rate enters the drift. -/
theorem noClick_cp (hH : H.IsHermitian) (hη : η ≤ 1) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MatrixMap.IsCompletelyPositive (noClick H J a η b t).toLinearMap := by
  refine isCompletelyPositive_exp_of_drift_gain (silent H J a η b)
    (drift H J - ((b : ℂ) / 2) • (1 : M))
    _ (missed_cp J a hη) ?_ ht
  intro ρ
  simp only [silent_apply, generator_eq_drift hH, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    _root_.sub_apply, _root_.smul_apply,
    _root_.sum_apply, gain, ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]
  rw [show (b : ℂ) • ρ = ((b : ℂ) / 2) • ρ + ((b : ℂ) / 2) • ρ by
    rw [← add_smul, add_halves]]
  abel

/-- Conditional evolution of positive inputs for all nonnegative times. -/
theorem noClick_pos (hH : H.IsHermitian) (hη : η ≤ 1) (b : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ρ : M} (hρ : ρ.PosSemidef) : (noClick H J a η b t ρ).PosSemidef :=
  (noClick_cp J a hH hη b ht).IsPositive hρ

end
end PhyslibQuantumOptics.Detector
