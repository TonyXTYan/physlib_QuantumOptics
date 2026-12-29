/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.LinearOptics.InducedCoherence
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# An atom entangled with a single emitted photon

The two decay channels end in orthogonal atomic levels and orthogonal
photonic qubit modes. The residual mode, for example frequency or atomic
motion, can retain which-channel information. The amplitudes of the
branches |00⟩ and |11⟩ are vectors in the same residual Hilbert space.
We assume one emission per herald. Neither branch may be discarded.

* `compensate` aligns the branch phase, including at zero overlap.
* `visibility` separates branching imbalance from residual distinguishability.
* `fidelity_eq` computes the squared fidelity with Φ⁺ after alignment.
* `probability` gives every joint probability for arbitrary spin and
  two-mode projective axes.
-/

namespace PhyslibQuantumOptics.Interface

open PhyslibQuantumMechanics Circuit Bragg Real
open scoped ComplexInnerProductSpace ComplexConjugate

noncomputable section

/-- Phase-corrected emission amplitudes including the branch weights. -/
structure State (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  u : H
  v : H
  total : ‖u‖^2 + ‖v‖^2 = 1
  aligned : ⟪u, v⟫ = (‖⟪u, v⟫‖ : ℂ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A known relative phase can be removed by a local phase on port
one. If the residual records are orthogonal the phase is immaterial. -/
def compensate (u v : H) (h : ‖u‖^2 + ‖v‖^2 = 1) : State H where
  u := u
  v := ph (-Complex.arg ⟪u,v⟫) • v
  total := by rw [norm_smul, ph, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h
  aligned := by
    rw [inner_smul_right, norm_mul, ph, Complex.norm_exp_ofReal_mul_I, one_mul]
    let z := ⟪u,v⟫
    change Complex.exp (↑(-z.arg) * Complex.I) * z = ↑‖z‖
    calc
      _ = Complex.exp (↑(-z.arg) * Complex.I) *
          (‖z‖ * Complex.exp (z.arg * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf; simp

namespace State

variable (s : State H)

/-- Transverse contrast after tracing over the residual mode. -/
def contrast : ℝ := 2 * ‖⟪s.u,s.v⟫‖

theorem range : s.contrast ∈ Set.Icc (0 : ℝ) 1 := by
  unfold contrast
  have h := norm_inner_le_norm (𝕜 := ℂ) s.u s.v
  exact ⟨by positivity, by nlinarith [s.total, sq_nonneg (‖s.u‖ - ‖s.v‖)]⟩

theorem visibility : s.contrast = 2 * ‖s.u‖ * ‖s.v‖ * ‖overlap s.u s.v‖ := by
  rcases eq_or_ne s.u 0 with hu|hu
  · simp [contrast, hu]
  rcases eq_or_ne s.v 0 with hv|hv
  · simp [contrast, hv]
  simp only [contrast, overlap, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  have hp := norm_ne_zero_iff.mpr hu
  have hq := norm_ne_zero_iff.mpr hv
  field_simp

/-- Projection onto the normalised Bell vector, leaving the residual
degrees of freedom unmeasured. -/
def fidelity : ℝ := ‖((√2 / 2 : ℝ) : ℂ) • (s.u + s.v)‖^2

theorem fidelity_eq : s.fidelity = (1 + s.contrast) / 2 := by
  rw [fidelity, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq, Bell.half_sq, @norm_add_sq ℂ, s.aligned]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, contrast]
  linarith [s.total]

/-- Sum the two branch amplitudes at the selected output port pair.
The squared norm sums over all unresolved final modes. -/
def prob (U V : Gate) (a b : Bool) : ℝ :=
  ‖(U (index a) 0 * V (index b) 0) • s.u + (U (index a) 1 * V (index b) 1) • s.v‖^2

theorem trace (U V : Gate) (a b : Bool) :
    s.prob U V a b =
      ‖s.u‖^2 * (row U a).d₀ * (row V b).d₀ +
      ‖s.v‖^2 * (row U a).d₁ * (row V b).d₁ +
      s.contrast * ((row U a).cross * (row V b).cross).re := by
  rw [prob, @norm_add_sq ℂ, inner_smul_left, inner_smul_right, s.aligned]
  have e : conj (U (index a) 0 * V (index b) 0) *
      (U (index a) 1 * V (index b) 1 * (‖⟪s.u,s.v⟫‖ : ℂ)) =
      (‖⟪s.u,s.v⟫‖ : ℂ) * conj ((row U a).cross * (row V b).cross) := by
    simp [row]
    ring
  simp only [e, norm_smul, norm_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
    Complex.conj_re, row, Complex.normSq_eq_norm_sq, contrast]
  ring

/-- General local analysers with polar angles θ,η and azimuths α,β.
The two singles have a common branching imbalance. -/
theorem probability (θ α η β : ℝ) (a b : Bool) :
    s.prob (analyser θ α) (analyser η β) a b =
      (1 + (sign a * cos θ + sign b * cos η) * (‖s.u‖^2 - ‖s.v‖^2) +
       sign a * sign b * (cos θ * cos η +
         s.contrast * sin θ * sin η * cos (α + β))) / 4 := by
  rw [trace, row_analyser, row_analyser]
  dsimp only
  rw [mul_mul_mul_comm _ (ph α), ← ph_add, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, ph_re]
  linear_combination ((1 + sign a * sign b * cos θ * cos η) / 4) * s.total

end State
end
end PhyslibQuantumOptics.Interface
