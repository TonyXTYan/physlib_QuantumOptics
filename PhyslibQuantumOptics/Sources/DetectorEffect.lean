/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.DetectedDynamics
import PhyslibQuantumMechanics.AtomicPhysics.DrivenAtom

/-!
# A uniform bound on long gaps in a photon record

## Overview

An empty gate can be much more likely for an atom that can enter a
dark state. We first bound this probability for a two-level atom. A
weighted trace decays at a known rate even though the instantaneous
emission rate can vanish on the ground state.

In lifetime units take unit drive, detuning within 1/30 of −1/2,
one-half efficiency and background rate 1/100. Use the Hermitian weight
with diagonal 62, 52 and upper off-diagonal −6−9i. The weight lies
between 45 and 69 times the identity. Its adjoint derivative under
the absence of a record is at most −13/100 times the weight.

## Key results

* `weight_bounds` compares the weight with the trace on every positive matrix.
* `weight_decay` proves the pointwise adjoint inequality on the full interval.
* `weighted_gate` allows any differentiable evolution obeying this inequality.
* `gate_bound` gives a bound uniform in the initial density matrix.

## Hypotheses

The transition has exactly one decay channel. Frequencies are angular
and the signed detuning is laser minus atom. The gate has a fixed
efficiency and independent Poisson background with no dead time.
-/

namespace PhyslibQuantumOptics.Detector

open Matrix PhyslibQuantumMechanics.AtomicPhysics
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- The expectation of a Hermitian matrix with entries a, b on the
diagonal and x + iy in the upper off-diagonal position. -/
def probe (a b x y : ℝ) (ρ : Mat) : ℝ :=
  a * (ρ 0 0).re + b * (ρ 1 1).re + 2 * (x * (ρ 0 1).re + y * (ρ 0 1).im)

/-- A two-by-two test for positivity of a real-valued linear observable. -/
theorem probe_nonneg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : x^2 + y^2 ≤ a*b) {ρ : Mat} (hρ : ρ.PosSemidef) :
    0 ≤ probe a b x y ρ := by
  have h₀ : 0 ≤ (ρ 0 0).re := (hρ.diag_nonneg (i := 0)).1
  have h₁ : 0 ≤ (ρ 1 1).re := (hρ.diag_nonneg (i := 1)).1
  have hdet : (ρ 0 1).re^2 + (ρ 0 1).im^2 ≤ (ρ 0 0).re * (ρ 1 1).re := by
    have h : 0 ≤ ρ.det.re := hρ.det_nonneg.1
    have hi : (ρ 0 0).im = 0 := (hρ.diag_nonneg (i := 0)).2.symm
    rw [det_fin_two, ← hρ.isHermitian.apply 1 0, Complex.star_def, Complex.mul_conj,
      Complex.sub_re, Complex.mul_re, hi, Complex.ofReal_re, Complex.normSq_apply] at h
    nlinarith
  have hc := mul_le_mul hd hdet (by positivity) (mul_nonneg ha hb)
  have hp : 4 * (x * (ρ 0 1).re + y * (ρ 0 1).im)^2 ≤
      (a * (ρ 0 0).re + b * (ρ 1 1).re)^2 := by
    nlinarith only [hc, sq_nonneg (x * (ρ 0 1).im - y * (ρ 0 1).re),
      sq_nonneg (a * (ρ 0 0).re - b * (ρ 1 1).re)]
  let u := a * (ρ 0 0).re + b * (ρ 1 1).re
  let v := 2 * (x * (ρ 0 1).re + y * (ρ 0 1).im)
  have hv : (-v)^2 ≤ u^2 := by unfold u v; nlinarith only [hp]
  have hu : 0 ≤ u := add_nonneg (mul_nonneg ha h₀) (mul_nonneg hb h₁)
  have := le_of_sq_le_sq hv hu
  change 0 ≤ u + v
  linarith

/-- Weighted probability of a conditional state. -/
def weight (ρ : Mat) : ℝ := probe 62 52 (-6) (-9) ρ

/-- The weight is linear even for unnormalised states. -/
def weightMap : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := weight
    map_add' := by
      intro A B
      simp only [weight, probe, Matrix.add_apply, Complex.add_re, Complex.add_im]
      ring
    map_smul' := by
      intro c A
      simp [weight, probe, Complex.real_smul]
      ring }

/-- Comparison of the linear weight with ordinary probability. -/
theorem weight_bounds {ρ : Mat} (hρ : ρ.PosSemidef) :
    45 * mass ρ ≤ weight ρ ∧ weight ρ ≤ 69 * mass ρ := by
  have h₀ := probe_nonneg (a := 17) (b := 7) (x := -6) (y := -9)
    (by norm_num) (by norm_num) (by norm_num) hρ
  have h₁ := probe_nonneg (a := 7) (b := 17) (x := 6) (y := 9)
    (by norm_num) (by norm_num) (by norm_num) hρ
  simp only [weight, mass, probe, trace_fin_two, Complex.add_re] at *
  constructor <;> linarith

/-- The conditional generator at unit drive and linewidth with a
half-efficient counter and one background event per hundred lifetimes. -/
def gateGenerator (d : ℝ) := silent (drive d 1) (decay 1) () (1/2) (1/100)

/-- The residual of the adjoint differential inequality is an explicit
Hermitian observable affine in the detuning. -/
theorem residual_eq (d : ℝ) {ρ : Mat} (hρ : ρ.IsHermitian) :
    -weight (gateGenerator d ρ) - 13/100 * weight ρ =
      probe (39/25) (144/25) (-9*d-57/25) (6*d+79/50) ρ := by
  have h₀ : (ρ 0 0).im = 0 := by
    have h := congrArg Complex.im (hρ.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h₁ : (ρ 1 1).im = 0 := by
    have h := congrArg Complex.im (hρ.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  simp [gateGenerator, silent_apply, PhyslibQuantumMechanics.Lindblad.generator_apply,
    weight, probe, drive, decay, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ← hρ.apply 1 0,
    Complex.mul_re, Complex.mul_im, h₀, h₁]
  ring

/-- One weight works for the whole detuning band. -/
theorem weight_decay {d : ℝ} (hd : |d + 1/2| ≤ 1/30) {ρ : Mat} (hρ : ρ.PosSemidef) :
    weight (gateGenerator d ρ) + 13/100 * weight ρ ≤ 0 := by
  have h := abs_le.mp hd
  have hx := sq_le_sq' (show -(63/25) ≤ -9*d-57/25 by linarith)
    (show -9*d-57/25 ≤ 63/25 by linarith)
  have hy := sq_le_sq' (show -(81/50) ≤ 6*d+79/50 by linarith)
    (show 6*d+79/50 ≤ 81/50 by linarith)
  have hz : 0 ≤ probe (39/25) (144/25) (-9*d-57/25) (6*d+79/50) ρ :=
    probe_nonneg (by norm_num) (by norm_num) (by linarith) hρ
  rw [← residual_eq d hρ.isHermitian] at hz
  linarith

/-- An integrated bound for a differentiable positive evolution. This
form also permits loss of probability at an absorbing boundary. -/
theorem weighted_gate {ρ : ℝ → Mat} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ t ∈ Set.Icc 0 T, (ρ t).PosSemidef)
    (hc : ContinuousOn (fun t => weight (ρ t)) (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, ∃ v : ℝ, HasDerivAt (fun s => weight (ρ s)) v t ∧
      v + 13/100 * weight (ρ t) ≤ 0) :
    mass (ρ T) ≤ 23/15 * Real.exp (-(13/100) * T) * mass (ρ 0) := by
  let f (t : ℝ) := weight (ρ t) * Real.exp (13/100 * t)
  have hf : AntitoneOn f (Set.Icc 0 T) := by
    have h (t : ℝ) (ht : t ∈ interior (Set.Icc 0 T)) :
        DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
      rw [interior_Icc] at ht
      obtain ⟨v, dv, hv⟩ := hd t ht
      have e := dv.mul (((hasDerivAt_id' t).const_mul (13/100)).exp)
      refine ⟨e.differentiableAt, ?_⟩
      refine e.deriv.le.trans ?_
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hv (Real.exp_pos (13/100*t)).le]
    exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hc.mul (by fun_prop)) (fun t ht => (h t ht).1.differentiableWithinAt)
      (fun t ht => (h t ht).2)
  have h := hf (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [f, mul_zero, Real.exp_zero, mul_one] at h
  have hw := weight_bounds (hρ 0 (Set.left_mem_Icc.mpr hT))
  have hw' := weight_bounds (hρ T (Set.right_mem_Icc.mpr hT))
  rw [neg_mul, Real.exp_neg, mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
    le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right hw'.1 (Real.exp_pos (13/100*T)).le]

/-- The uniform no-record bound holds for a positive input of any
mass. It can therefore be applied again after an unobserved interval. -/
theorem gate_bound {ρ : Mat} (hρ : ρ.PosSemidef) {d T : ℝ}
    (hd : |d + 1/2| ≤ 1/30) (hT : 0 ≤ T) :
    mass (noClick (drive d 1) (decay 1) () (1/2) (1/100) T ρ) ≤
      23/15 * Real.exp (-(13/100) * T) * mass ρ := by
  let x (t : ℝ) := noClick (drive d 1) (decay 1) () (1/2) (1/100) t ρ
  have hpos (t : ℝ) (ht : 0 ≤ t) : (x t).PosSemidef :=
    noClick_pos (decay 1) () (drive_hermitian _ _) (by norm_num) _ ht hρ
  have hder (t : ℝ) : HasDerivAt (fun s => weight (x s))
      (weight (gateGenerator d (x t))) t :=
    weightMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_noClick (drive d 1) (decay 1) () (1/2) (1/100) ρ t)
  have h := weighted_gate (ρ := x) hT (fun t ht => hpos t ht.1)
    (fun t _ => (hder t).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_, hder t, weight_decay hd (hpos t ht.1.le)⟩)
  simpa only [x, noClick_zero, one_apply_eq_self] using h

end
end PhyslibQuantumOptics.Detector
