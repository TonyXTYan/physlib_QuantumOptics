/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CountMoments

/-!
# Covariance from two marked photons

## Overview

To compute a joint moment, mark one count in each of two windows.
The later measurement uses the earlier marked state propagated through
the gap. For its mean alone, use the unmarked state. Subtracting the
product of the means leaves precisely the memory of the first count.

## Key results

* `joint_product` computes the product moment as the trace after both
  marked evolutions.
* `joint_covariance` proves the corresponding centred sum over all pairs.
* `covariance_of_reset` shows that erasing the intermediate state
  independently of the count makes this covariance vanish.

## Hypotheses

Use positive count maps with summable marked evolutions. For bounded
jump models these are given by `hasSum_marked`. The gap is any
positive trace-preserving evolution. No stationarity, perfect detection
or independence of the records is required.
-/

namespace PhyslibQuantumOptics.Counting

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "Op" => M →L[ℂ] M

variable {A B : Window ι} {X Y : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ}

/-- Summing the count times its probability gives the trace of
the output with one count marked. -/
theorem Window.marked_mean (hX : HasSum (fun n : ℕ => n • A.out n) X) (ρ : M) :
    HasSum (fun n : ℕ => A.prob ρ n * n) (X ρ).trace.re := by
  apply ((hX.mapL (ContinuousLinearMap.apply ℂ M ρ)).mapL (weight ι)).congr_fun
  intro n
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm]
  rfl

/-- A product moment uses a marked evolution in each window. This also
proves absolute convergence of the double sum. -/
theorem joint_product (hX : HasSum (fun n : ℕ => n • A.out n) X)
    (hY : HasSum (fun n : ℕ => n • B.out n) Y)
    (gap : Op) {ρ : M} (hgap : ∀ {σ : M}, σ.PosSemidef → (gap σ).PosSemidef)
    (hρ : ρ.PosSemidef) :
    HasSum (fun p : ℕ × ℕ => joint A B gap ρ p.1 p.2 * p.2 * p.1)
      (Y (gap (X ρ))).trace.re := by
  refine hasSum_rows
    (fun p => mul_nonneg (mul_nonneg (B.positive p.2
      (hgap (A.positive p.1 hρ))).trace_nonneg.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (fun n => (Window.marked_mean hY (gap (A.out n ρ))).mul_right (n : ℝ)) ?_
  apply ((((hX.mapL (ContinuousLinearMap.apply ℂ M ρ)).mapL gap).mapL Y).mapL
    (weight ι)).congr_fun
  intro n
  rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm]
  rfl

/-- Covariance of two counts. The gap transports the marked state for the
cross moment and the unconditional state for the later mean. -/
def covariance (A : Window ι) (X Y gap : Op) (ρ : M) : ℝ :=
  (Y (gap (X ρ))).trace.re - (X ρ).trace.re * (Y (gap (A.total ρ))).trace.re

/-- The trace difference equals the centred product summed against
the actual joint law on all pairs of natural numbers. -/
theorem joint_covariance (hX : HasSum (fun n : ℕ => n • A.out n) X)
    (hY : HasSum (fun n : ℕ => n • B.out n) Y)
    (gap : Op) {ρ : M} (hgap : ∀ {σ : M}, σ.PosSemidef → (gap σ).PosSemidef)
    (htr : ∀ σ : M, (gap σ).trace = σ.trace) (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    HasSum (fun p : ℕ × ℕ =>
      joint A B gap ρ p.1 p.2 * (p.1 - (X ρ).trace.re) * (p.2 - (Y (gap (A.total ρ))).trace.re))
      (covariance A X Y gap ρ) := by
  let a := (X ρ).trace.re
  let b := (Y (gap (A.total ρ))).trace.re
  obtain ⟨hp, hm⟩ := joint_law A B gap hgap htr hρ h1
  have hf : HasSum (fun p : ℕ × ℕ => joint A B gap ρ p.1 p.2 * p.1) a :=
    hasSum_rows (fun p => mul_nonneg (hp _ _) (Nat.cast_nonneg _))
      (fun n => (joint_first A B gap ρ htr n).mul_right (n : ℝ))
      (Window.marked_mean hX ρ)
  have hs : HasSum (fun p : ℕ × ℕ => joint A B gap ρ p.1 p.2 * p.2) b := by
    apply (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
    exact hasSum_rows (fun p => mul_nonneg (hp _ _) (Nat.cast_nonneg _))
      (fun m => (joint_second A B gap ρ m).mul_right (m : ℝ))
      (Window.marked_mean hY _)
  have h := (((joint_product hX hY gap hgap hρ).sub (hf.mul_right b)).sub
    (hs.mul_right a)).add (hm.mul_right (a*b))
  rw [show covariance A X Y gap ρ = (Y (gap (X ρ))).trace.re - a*b - b*a + 1*(a*b) by
    unfold covariance a b; ring]
  apply h.congr_fun
  intro p
  unfold a b
  ring

/-- A gap that resets its input to a fixed density matrix times the
input weight erases the covariance, whatever the second counting law. -/
theorem covariance_of_reset (A : Window ι) (X Y gap : Op) (ρ σ : M) (h1 : ρ.trace = 1)
    (hreal : (X ρ).trace.im = 0)
    (hreset : ∀ τ, gap τ = τ.trace • σ) :
    covariance A X Y gap ρ = 0 := by
  rw [covariance, hreset, hreset, A.trace, h1, one_smul, map_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, hreal, zero_mul, sub_zero, sub_self]

end
end PhyslibQuantumOptics.Counting
