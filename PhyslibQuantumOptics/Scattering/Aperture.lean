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
nonzero on the common open patch (pointwise or almost everywhere with respect to an
`IsOpenPosMeasure`). For 3D transverse electromagnetic far fields represented in fixed
Cartesian components (`ℂ³`), a polarization-preserving analyser only needs to be injective on
the direction-dependent 2D transverse subspace `k⊥` (`transverseSubspace`), not on all of `ℂ³`.
Dropping an entire transverse polarization is not covered.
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

/-- Almost-everywhere version of `exterior_components_proportional_of_common_mask` (e.g. from
Cauchy–Schwarz equality in `L²` with respect to an `IsOpenPosMeasure`). -/
theorem exterior_components_proportional_of_common_mask_ae
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    (hrank : 1 < Module.rank ℝ E) {F G : I → E → ℂ}
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) {0}ᶜ)
    (hG : ∀ i, AnalyticOnNhd ℝ (G i) {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {w : I → E → ℂ} (hw : ∀ i, ∀ᵐ x ∂μ.restrict U, w i x ≠ 0) {c : ℂ}
    (h : ∀ i, ∀ᵐ x ∂μ.restrict U, w i x * F i x = c * (w i x * G i x)) :
    ∀ i, EqOn (F i) (c • G i) {0}ᶜ := by
  intro i
  apply eqOn_punctured_of_ae_eqOn_open (μ := μ) hrank (hF i) (hG i) hU hne hU0
  filter_upwards [hw i, h i] with x hwx hx
  change F i x = c * G i x
  apply mul_left_cancel₀ hwx
  calc
    w i x * F i x = c * (w i x * G i x) := hx
    _ = w i x * (c * G i x) := by ac_rfl

/-- A common angularly varying complex-linear analyser which is injective on a
direction-dependent subspace `T x ≤ V` (for example the 2D transverse plane `x⊥ ⊂ ℂ³`) cannot
make analytic exterior fields lying in `T` proportional on an open patch unless they already
share that proportionality globally. It may mix polarization components and need not have
analytic entries. -/
theorem exterior_proportional_of_injective_analyser_on
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (hrank : 1 < Module.rank ℝ E) {F G : E → V}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {T : E → Submodule ℂ V}
    (hFT : ∀ x ∈ U, F x ∈ T x) (hGT : ∀ x ∈ U, G x ∈ T x)
    {M : E → V →ₗ[ℂ] W} (hM : ∀ x ∈ U, ∀ v ∈ T x, M x v = 0 → v = 0) {c : ℂ}
    (h : ∀ x ∈ U, M x (F x) = c • M x (G x)) :
    EqOn F (c • G) {0}ᶜ := by
  apply eqOn_punctured_of_eqOn_open hrank hF hG hU hne hU0
  intro x hx
  change F x = c • G x
  have hsub : F x - c • G x ∈ T x := (T x).sub_mem (hFT x hx) ((T x).smul_mem c (hGT x hx))
  have hzero : M x (F x - c • G x) = 0 := by
    rw [map_sub, map_smul, h x hx, sub_self]
  exact sub_eq_zero.1 (hM x hx _ hsub hzero)

/-- Almost-everywhere version of `exterior_proportional_of_injective_analyser_on` for an
`IsOpenPosMeasure` `μ`. -/
theorem exterior_proportional_of_injective_analyser_on_ae
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (hrank : 1 < Module.rank ℝ E) {F G : E → V}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {T : E → Submodule ℂ V}
    (hFT : ∀ᵐ x ∂μ.restrict U, F x ∈ T x) (hGT : ∀ᵐ x ∂μ.restrict U, G x ∈ T x)
    {M : E → V →ₗ[ℂ] W} (hM : ∀ᵐ x ∂μ.restrict U, ∀ v ∈ T x, M x v = 0 → v = 0) {c : ℂ}
    (h : ∀ᵐ x ∂μ.restrict U, M x (F x) = c • M x (G x)) :
    EqOn F (c • G) {0}ᶜ := by
  apply eqOn_punctured_of_ae_eqOn_open (μ := μ) hrank hF hG hU hne hU0
  filter_upwards [hFT, hGT, hM, h] with x hFx hGx hMx hx
  change F x = c • G x
  have hsub : F x - c • G x ∈ T x := (T x).sub_mem hFx ((T x).smul_mem c hGx)
  have hzero : M x (F x - c • G x) = 0 := by
    rw [map_sub, map_smul, hx, sub_self]
  exact sub_eq_zero.1 (hMx _ hsub hzero)

/-- The same conclusion for a common angularly varying complex-linear analyser
which is injective on the entire ambient space `V` on the open patch.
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

/-- The complex transverse subspace `k⊥ = {v ∈ ℂ^ι | ∑ i, k_i v_i = 0}` at direction `k ∈ ℝ^ι`. -/
noncomputable def transverseSubspace {ι : Type*} [Fintype ι] (k : ι → ℝ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (pairingCLM k).toLinearMap

@[simp] lemma mem_transverseSubspace {ι : Type*} [Fintype ι] {k : ι → ℝ} {v : ι → ℂ} :
    v ∈ transverseSubspace k ↔ ∑ i, (k i : ℂ) * v i = 0 := by
  simp [transverseSubspace]

/-- **Transverse far-field analyser theorem.** A common analyser that is injective on the
transverse plane `k⊥` (e.g. a polarization-preserving optical system or 2-channel transverse
detector `ℂ³ → ℂ²`) cannot make distinct analytic transverse far fields proportional on an
open patch. -/
theorem exterior_transverse_proportional_of_analyser
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W]
    (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → (ι → ℂ)}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    (hFt : ∀ x ∈ U, F x ∈ transverseSubspace x) (hGt : ∀ x ∈ U, G x ∈ transverseSubspace x)
    {M : (ι → ℝ) → (ι → ℂ) →ₗ[ℂ] W}
    (hM : ∀ x ∈ U, ∀ v ∈ transverseSubspace x, M x v = 0 → v = 0) {c : ℂ}
    (h : ∀ x ∈ U, M x (F x) = c • M x (G x)) :
    EqOn F (c • G) {0}ᶜ := by
  have hUeq : ∀ x ∈ U, F x = c • G x := by
    intro x hx
    have hsub : F x - c • G x ∈ transverseSubspace x :=
      (transverseSubspace x).sub_mem (hFt x hx) ((transverseSubspace x).smul_mem c (hGt x hx))
    have hzero : M x (F x - c • G x) = 0 := by
      rw [map_sub, map_smul, h x hx, sub_self]
    exact sub_eq_zero.1 (hM x hx _ hsub hzero)
  intro k hk
  ext i
  let P : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hFi : AnalyticOnNhd ℝ (fun x => F x i) {0}ᶜ := fun x hx => by
    change AnalyticAt ℝ (P ∘ F) x
    exact (P.analyticAt (F x)).comp (hF x hx)
  have hGi : AnalyticOnNhd ℝ (fun x => G x i) {0}ᶜ := fun x hx => by
    change AnalyticAt ℝ (P ∘ G) x
    exact (P.analyticAt (G x)).comp (hG x hx)
  exact eqOn_punctured_of_eqOn_open (one_lt_rank_pi hcard) hFi hGi hU hne hU0
    (fun x hx => congrFun (hUeq x hx) i) hk

/-- Almost-everywhere version of `exterior_transverse_proportional_of_analyser`. -/
theorem exterior_transverse_proportional_of_analyser_ae
    {ι W : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    [μ.IsOpenPosMeasure] [AddCommGroup W] [Module ℂ W]
    (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → (ι → ℂ)}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    (hFt : ∀ᵐ x ∂μ.restrict U, F x ∈ transverseSubspace x)
    (hGt : ∀ᵐ x ∂μ.restrict U, G x ∈ transverseSubspace x)
    {M : (ι → ℝ) → (ι → ℂ) →ₗ[ℂ] W}
    (hM : ∀ᵐ x ∂μ.restrict U, ∀ v ∈ transverseSubspace x, M x v = 0 → v = 0) {c : ℂ}
    (h : ∀ᵐ x ∂μ.restrict U, M x (F x) = c • M x (G x)) :
    EqOn F (c • G) {0}ᶜ := by
  have hUeq : ∀ᵐ x ∂μ.restrict U, F x = c • G x := by
    filter_upwards [hFt, hGt, hM, h] with x hFx hGx hMx hx
    have hsub : F x - c • G x ∈ transverseSubspace x :=
      (transverseSubspace x).sub_mem hFx ((transverseSubspace x).smul_mem c hGx)
    have hzero : M x (F x - c • G x) = 0 := by
      rw [map_sub, map_smul, hx, sub_self]
    exact sub_eq_zero.1 (hMx _ hsub hzero)
  intro k hk
  ext i
  let P : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hFi : AnalyticOnNhd ℝ (fun x => F x i) {0}ᶜ := fun x hx => by
    change AnalyticAt ℝ (P ∘ F) x
    exact (P.analyticAt (F x)).comp (hF x hx)
  have hGi : AnalyticOnNhd ℝ (fun x => G x i) {0}ᶜ := fun x hx => by
    change AnalyticAt ℝ (P ∘ G) x
    exact (P.analyticAt (G x)).comp (hG x hx)
  have hUeqi : (fun x => F x i) =ᵐ[μ.restrict U] c • (fun x => G x i) := by
    filter_upwards [hUeq] with x hx
    exact congrFun hx i
  exact eqOn_punctured_of_ae_eqOn_open (μ := μ) (one_lt_rank_pi hcard) hFi hGi hU hne hU0 hUeqi hk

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
