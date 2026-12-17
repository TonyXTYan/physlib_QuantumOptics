/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import PhyslibQuantumOptics.Analysis.FourierAnalytic
import PhyslibQuantumOptics.Analysis.PuncturedIdentity

/-!
# Exact aperture proportionality for analytic exterior fields

The exterior representation is an explicit input here, not a theorem about fields inside
material interfaces. A bounded material system in a common homogeneous exterior is a
candidate for obtaining such a representation via equivalent sources. The same complex
proportionality constant must work in every retained component; independent per-component
phases are insufficient. A common angular mask need not be analytic; it only needs to be
nonzero on the common open patch. Dropping an entire polarization is not covered.
-/

open Set MeasureTheory
open scoped BigOperators

namespace PhyslibQuantumOptics

/-- A shared, nonvanishing mask on an open patch cannot make analytic exterior
components proportional unless they already share that proportionality globally.
Apply this to fixed Cartesian components of the transverse far field, not to components
in an arbitrary direction-dependent polarization basis. -/
theorem exterior_components_proportional_of_common_mask
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {F G : I → E → ℂ}
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) {0}ᶜ)
    (hG : ∀ i, AnalyticOnNhd ℝ (G i) {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {w : I → E → ℂ} (hw : ∀ i x, x ∈ U → w i x ≠ 0) {c : ℂ}
    (h : ∀ i x, x ∈ U → w i x * F i x = c * (w i x * G i x)) :
    ∀ i, EqOn (F i) (c • G i) {0}ᶜ := by
  intro i
  apply eqOn_punctured_of_eqOn_open hrank (hF i) (hG i) hU hne hU0
  intro x hx
  change F i x = c * G i x
  apply mul_left_cancel₀ (hw i x hx)
  calc
    w i x * F i x = c * (w i x * G i x) := h i x hx
    _ = w i x * (c * G i x) := by ac_rfl

/-- The same conclusion for a common angularly varying complex-linear analyser
which is injective on the represented polarization space on the open patch.
It may mix polarization components; it need not have analytic entries. -/
theorem exterior_proportional_of_injective_analyser
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommMonoid W] [Module ℂ W]
    (hrank : 1 < Module.rank ℝ E) {F G : E → V}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {M : E → V →ₗ[ℂ] W} (hM : ∀ x ∈ U, Function.Injective (M x)) {c : ℂ}
    (h : ∀ x ∈ U, M x (F x) = c • M x (G x)) :
    EqOn F (c • G) {0}ᶜ := by
  apply eqOn_punctured_of_eqOn_open hrank hF hG hU hne hU0
  intro x hx
  change F x = c • G x
  apply hM x hx
  rw [map_smul]
  exact h x hx

/-- A Cartesian component of the outgoing unit direction, regarded as complex,
is real-analytic off the origin. Products and finite sums of these coordinates give
the angular coefficients in cross products and transverse projections. -/
theorem analyticOnNhd_complex_direction_component {ι : Type*} [Fintype ι] (i : ι) :
    AnalyticOnNhd ℝ (fun k : ι → ℝ => (direction k i : ℂ)) {0}ᶜ := by
  intro k hk
  let C := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  change AnalyticAt ℝ (C ∘ direction) k
  exact (C.analyticAt (direction k)).comp (analyticAt_direction (show k ≠ 0 from hk))

/-- Each fixed Cartesian component of an exterior field is analytic when represented
as a finite sum of angular analytic coefficients times bounded-source Fourier far fields.
This is a closure theorem for the representation, not a derivation of that representation
from the Maxwell transmission problem. -/
theorem analyticOnNhd_exterior_fourier_mix
    {X J ι : Type*} [MeasurableSpace X] [Fintype J] [Fintype ι]
    {μ : Measure X} {f : J → X → ℂ} {φ : X → ι → ℝ}
    (hf : ∀ j, Integrable (f j) μ)
    (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R)
    (κ : ℝ) {a : J → (ι → ℝ) → ℂ}
    (ha : ∀ j, AnalyticOnNhd ℝ (a j) {0}ᶜ) :
    AnalyticOnNhd ℝ (fun k => ∑ j, a j k * farFieldExt μ (f j) φ κ k) {0}ᶜ := by
  classical
  intro k hk
  have hs (S : Finset J) :
      AnalyticAt ℝ (fun q => ∑ j ∈ S, a j q * farFieldExt μ (f j) φ κ q) k := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : ι → ℝ => (0 : ℂ)) k)
    | @insert j S hj ih =>
      simpa only [Finset.sum_insert hj] using
        (((ha j k hk).fun_mul (analyticOnNhd_farFieldExt (hf j) hφ hR κ k hk)).fun_add ih)
  exact hs Finset.univ

end PhyslibQuantumOptics
