/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# One-dimensional Paley–Wiener: analyticity of Fourier transforms of compact profiles

For `f` integrable on `[-R, R]`, the transform `F(ω) = ∫_{-R}^{R} f(z) e^{iωz} dz` extends to
an entire function of `ω ∈ ℂ`; hence `F` is real-analytic on `ℝ`. Mathlib (v4.36) has no
statement of this; it is proved here from differentiation under the integral sign and
Cauchy's theorem (`Differentiable.analyticAt`).

Use: wherever an amplitude is, along one variable, the Fourier transform of a compactly
supported profile (e.g. the phase-matching function of a medium of finite length, as a function
of the phase mismatch), the identity theorem applies: equality on a nonempty open band of
frequencies forces equality everywhere (`eq_of_eqOn_interval`). The several-variable version is
`PhyslibQuantumOptics.Analysis.FourierAnalytic`.

Candidate for the Physlib fork: `differentiable_fourierCompact`,
`analyticAt_fourierCompact`.
-/

open MeasureTheory Set Complex Metric

namespace PhyslibQuantumOptics

/-- `∫_{[-R,R]} f(z) e^{iwz} dz` for complex `w`. -/
noncomputable def fourierCompact (f : ℝ → ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  ∫ z in Icc (-R) R, f z * cexp (I * w * z)

lemma norm_cexp_I_mul_le {w : ℂ} {z R : ℝ} (hz : z ∈ Icc (-R) R) :
    ‖cexp (I * w * z)‖ ≤ Real.exp (‖w‖ * R) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le.2 hz) (norm_nonneg _)

/-- The compact-support Fourier transform is entire. -/
theorem differentiable_fourierCompact {f : ℝ → ℂ} {R : ℝ}
    (hf : IntegrableOn f (Icc (-R) R)) : Differentiable ℂ (fourierCompact f R) := by
  intro w₀
  have hR : ∀ z ∈ Icc (-R) R, |z| ≤ R := fun z hz => abs_le.2 hz
  set μ := volume.restrict (Icc (-R) R)
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun z : ℝ => f z * cexp (I * w * z)) μ :=
    fun w => hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ =>
      cexp (I * w * z)).aestronglyMeasurable
  set K : ℝ := Real.exp ((‖w₀‖ + 1) * R)
  have hbd : ∀ w ∈ ball w₀ 1, ∀ z ∈ Icc (-R) R, ‖cexp (I * w * z)‖ ≤ K := by
    intro w hw z hz
    refine (norm_cexp_I_mul_le hz).trans (Real.exp_le_exp.2 ?_)
    have h0 : 0 ≤ R := le_trans (abs_nonneg z) (hR z hz)
    have : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have := norm_le_of_mem_closedBall (ball_subset_closedBall hw)
      calc ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_le_norm_sub_add w w₀
        _ ≤ 1 + ‖w₀‖ := by
          have := mem_ball_iff_norm.1 hw; linarith
        _ = ‖w₀‖ + 1 := add_comm _ _
    exact mul_le_mul_of_nonneg_right this h0
  have hint : Integrable (fun z : ℝ => f z * cexp (I * w₀ * z)) μ := by
    refine Integrable.mono' (hf.norm.mul_const K) (hmeas w₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd w₀ (mem_ball_self one_pos) z hz) (norm_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := w₀)
    (F := fun w z => f z * cexp (I * w * z))
    (F' := fun w z => f z * (I * z * cexp (I * w * z)))
    (bound := fun z => ‖f z‖ * (R * K)) (ball_mem_nhds w₀ one_pos)
    (Filter.Eventually.of_forall hmeas) hint
    (hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ =>
      I * z * cexp (I * w₀ * z)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz w hw
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hR z hz) (hbd w hw z hz) (norm_nonneg _)
          (le_trans (abs_nonneg z) (hR z hz))) (norm_nonneg _))
    (hf.norm.mul_const _)
    (by
      refine Filter.Eventually.of_forall fun z w _ => ?_
      have h1 : HasDerivAt (fun w : ℂ => I * w * z) (I * z) w := by
        simpa using ((hasDerivAt_id w).const_mul I).mul_const (z : ℂ)
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (h1.cexp).const_mul (f z))
  exact key.2.differentiableAt

/-- Real-analyticity of `ω ↦ ∫_{[-R,R]} f(z) e^{iωz} dz` on `ℝ`. -/
theorem analyticAt_fourierCompact {f : ℝ → ℂ} {R : ℝ} (hf : IntegrableOn f (Icc (-R) R))
    (ω : ℝ) : AnalyticAt ℝ (fun ω : ℝ => fourierCompact f R ω) ω :=
  ((differentiable_fourierCompact hf).analyticAt (ω : ℂ)).restrictScalars.comp
    (ofRealCLM.analyticAt ω)

/-- **Identity theorem for compact-profile transforms.** If two such
transforms (supports `[-R₁, R₁]`, `[-R₂, R₂]`) satisfy `F₁ = c F₂` on a nonempty open set of frequencies (a spectral filter's
pass band), then `F₁ = c F₂` everywhere. -/
theorem eq_of_eqOn_interval {f₁ f₂ : ℝ → ℂ} {R₁ R₂ : ℝ} (h₁ : IntegrableOn f₁ (Icc (-R₁) R₁))
    (h₂ : IntegrableOn f₂ (Icc (-R₂) R₂)) {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    {c : ℂ} (hEq : EqOn (fun ω : ℝ => fourierCompact f₁ R₁ ω)
      (fun ω : ℝ => c * fourierCompact f₂ R₂ ω) U) (ω : ℝ) :
    fourierCompact f₁ R₁ ω = c * fourierCompact f₂ R₂ ω := by
  obtain ⟨z, hz⟩ := hUne
  have hA₁ : AnalyticOnNhd ℝ (fun ω : ℝ => fourierCompact f₁ R₁ ω) univ :=
    fun x _ => analyticAt_fourierCompact h₁ x
  have hA₂ : AnalyticOnNhd ℝ (fun ω : ℝ => c * fourierCompact f₂ R₂ ω) univ :=
    fun x _ => analyticAt_const.mul (analyticAt_fourierCompact h₂ x)
  exact hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ isPreconnected_univ (mem_univ z)
    (Filter.eventually_of_mem (hU.mem_nhds hz) hEq) (mem_univ ω)

end PhyslibQuantumOptics
