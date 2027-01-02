/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.IdealWindows

/-!
# Covariance from one-window variances

## Overview

For a stationary emitter let V(t) be the variance of a count over time
t. The covariance of counts of lengths t and s with a gap g equals
`(V(t+g+s) - V(t+g) - V(g+s) + V(g))/2`. This identifies the covariance
of the quantum count maps with a formula involving only one-window
statistics. The two windows need not have equal lengths.

## Key results

* `covariance_sum` sums the centred product against the joint law.
* `adjacent_covariance` uses the distribution of the combined count.
* `separated_covariance` handles a gap with unobserved emissions.

## Hypotheses

Use a stationary two-level atom with constant coefficients, positive
population decay, nonzero drive and ideal photon detection. Keep all
the jumps in the unconditional dynamics during the gap.
-/

namespace PhyslibQuantumOptics.Fluorescence.Ideal

open PhyslibQuantumOptics.Counting PhyslibQuantumMechanics.AtomicPhysics
open PhyslibQuantumMechanics.Lindblad Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {Γ Δ Ω t g s : ℝ}

private theorem hasSum_diagonals {f : ℕ × ℕ → ℝ} {r : ℝ}
    (hf : ∀ p, 0 ≤ f p)
    (hs : HasSum (fun n => ∑ p ∈ Finset.antidiagonal n, f p) r) :
    HasSum f r := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  apply e.hasSum_iff.mp
  have he (n : ℕ) : ∑' p : Finset.antidiagonal n, (f ∘ e) ⟨n,p⟩ =
      ∑ p ∈ Finset.antidiagonal n, f p := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort _ _
  have h : Summable (f ∘ e) := by
    apply (summable_sigma_of_nonneg (f := f ∘ e) (fun p => hf _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp_rw [he]
    exact hs.summable
  have heq := h.tsum_sigma
  simp_rw [he, hs.tsum_eq] at heq
  exact heq ▸ h.hasSum

/-- Variance for a single window from the exact finite-time Mandel parameter. -/
def variance (Γ Δ Ω t : ℝ) : ℝ :=
  (1 + mandel Γ Δ Ω t) * (single Γ Δ Ω * t)

/-- Covariance via the product of marked count maps. -/
def memory (Γ Δ Ω t g s : ℝ) : ℝ :=
  (marked (quiet Γ Δ Ω) (gain Γ) s (propagate Γ Δ Ω g
    (marked (quiet Γ Δ Ω) (gain Γ) t (stationary Γ Δ Ω)))).trace.re -
      (single Γ Δ Ω * t) * (single Γ Δ Ω * s)

private theorem marked_rate (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (ht : 0 ≤ t) :
    (marked (quiet Γ Δ Ω) (gain Γ) t (stationary Γ Δ Ω)).trace.re = single Γ Δ Ω * t := by
  have hm := Window.marked_mean (A := counter Γ Δ Ω ht)
    (hasSum_marked (quiet Γ Δ Ω) (gain Γ) ht) (stationary Γ Δ Ω)
  simp_rw [prob_eq_photonCount hΓ Δ Ω ht] at hm
  exact hm.unique (count_law hΓ Δ hΩ ht).2.2.1

/-- The trace expression equals the covariance summed over all measured pairs. -/
theorem covariance_sum (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    HasSum (fun p : ℕ × ℕ =>
      pair Γ Δ Ω t g s p.1 p.2 * (p.1 - single Γ Δ Ω * t) * (p.2 - single Γ Δ Ω * s))
      (memory Γ Δ Ω t g s) := by
  let G := evolve (drive Δ Ω) (decay Γ) g
  have hpos : ∀ {σ}, σ.PosSemidef → (G σ).PosSemidef :=
    fun {_} hσ => posSemidef_evolve (drive_hermitian Δ Ω) (decay Γ) hg hσ
  have hc := joint_covariance (A := counter Γ Δ Ω ht) (B := counter Γ Δ Ω hs)
    (hasSum_marked (quiet Γ Δ Ω) (gain Γ) ht) (hasSum_marked (quiet Γ Δ Ω) (gain Γ) hs)
    G hpos (trace_evolve_of_matrix _ _ _) (stationary_posSemidef hΓ Δ Ω)
    (stationary_trace ..)
  have he : G (stationary Γ Δ Ω) = stationary Γ Δ Ω := stationary_fixed hΓ Δ Ω g
  simp only [covariance, total_fixed hΓ, he, marked_rate hΓ Δ hΩ ht,
    marked_rate hΓ Δ hΩ hs] at hc
  exact hc

private theorem variance_law (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => photonCount Γ Δ Ω t n * (n - single Γ Δ Ω * t)^2)
      (variance Γ Δ Ω t) := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    obtain ⟨_, hn, hm, hf⟩ := count_law hΓ Δ hΩ le_rfl
    simpa [variance, factorialMoment] using centred hn hm hf
  exact variance_sum hΓ Δ hΩ hp

private theorem total_variance (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasSum (fun p : ℕ × ℕ => pair Γ Δ Ω t 0 s p.1 p.2 *
      ((p.1 : ℝ) + p.2 - single Γ Δ Ω * (t+s))^2) (variance Γ Δ Ω (t+s)) := by
  have hp := (pair_law hΓ Δ Ω ht le_rfl hs).1
  apply hasSum_diagonals (fun p => mul_nonneg (hp _ _) (sq_nonneg _))
  apply (variance_law hΓ Δ hΩ (add_nonneg ht hs)).congr_fun
  intro n
  rw [← adjacent_sum hΓ Δ Ω t s, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => pair Γ Δ Ω t 0 s k l * ((k:ℝ)+l-single Γ Δ Ω * (t+s))^2)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← Nat.cast_add, Nat.add_sub_of_le hle]

/-- The covariance of adjacent windows is half the variance gained
when they are combined in place of two independent observations. -/
theorem adjacent_covariance (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    memory Γ Δ Ω t 0 s =
      (variance Γ Δ Ω (t+s) - variance Γ Δ Ω t - variance Γ Δ Ω s)/2 := by
  obtain ⟨hp, _, hA, hB⟩ := pair_law hΓ Δ Ω ht le_rfl hs
  have h₁ : HasSum (fun p : ℕ × ℕ => pair Γ Δ Ω t 0 s p.1 p.2 *
      (p.1 - single Γ Δ Ω * t)^2) (variance Γ Δ Ω t) :=
    hasSum_rows (fun p => mul_nonneg (hp _ _) (sq_nonneg _))
      (fun n => (hA n).mul_right (((n:ℝ) - single Γ Δ Ω * t)^2)) (variance_law hΓ Δ hΩ ht)
  have h₂ : HasSum (fun p : ℕ × ℕ => pair Γ Δ Ω t 0 s p.1 p.2 *
      (p.2 - single Γ Δ Ω * s)^2) (variance Γ Δ Ω s) := by
    apply (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
    exact hasSum_rows (fun p => mul_nonneg (hp _ _) (sq_nonneg _))
      (fun m => (hB m).mul_right (((m:ℝ) - single Γ Δ Ω * s)^2)) (variance_law hΓ Δ hΩ hs)
  apply (covariance_sum hΓ Δ hΩ ht le_rfl hs).unique
  rw [div_eq_mul_inv]
  apply ((((total_variance hΓ Δ hΩ ht hs).sub h₁).sub h₂).mul_right (2:ℝ)⁻¹).congr_fun
  intro p
  ring

private theorem memory_sum (Γ Δ Ω t g s : ℝ) :
    memory Γ Δ Ω t 0 (g+s) = memory Γ Δ Ω t 0 g + memory Γ Δ Ω t g s := by
  unfold memory
  rw [marked_add, full_eq, full_eq]
  simp only [propagate_zero]
  simp only [_root_.add_apply, mul_apply_eq_comp, Matrix.trace_add, Complex.add_re,
    trace_evolve_of_matrix, propagate]
  ring

/-- For separated windows the covariance is a mixed finite difference of
one-window variances, including the variance of the unobserved gap. -/
theorem separated_covariance (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    memory Γ Δ Ω t g s =
      (variance Γ Δ Ω (t+g+s) - variance Γ Δ Ω (t+g) -
        variance Γ Δ Ω (g+s) + variance Γ Δ Ω g)/2 := by
  have h := memory_sum Γ Δ Ω t g s
  rw [adjacent_covariance hΓ Δ hΩ ht (add_nonneg hg hs), adjacent_covariance hΓ Δ hΩ ht hg,
    ← add_assoc t g s] at h
  linarith only [h]

end
end PhyslibQuantumOptics.Fluorescence.Ideal
