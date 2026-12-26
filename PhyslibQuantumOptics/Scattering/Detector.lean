/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Scattering.Aperture
import PhyslibQuantumOptics.Scattering.RadiationModel
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Overlap after a common aperture at one frequency

The detector compares two square-integrable amplitudes after the same linear analyser
`D x` at each direction. A scalar mask is the special case `D x = w x • LinearMap.id`.
The analyser may vary with direction and may discard components outside the subspace
`T x` occupied by the fields. It must be injective on that subspace almost everywhere
on a nonempty open patch. For light, `T x` can be the transverse plane.

Both results use analytic extensions of the patterns to nonzero direction vectors.
In `norm_overlap_detector_lt_one_of_disjoint` the measure is on the ambient space.
In `norm_overlap_sphere_detector_lt_one_of_disjoint` the measure is directly on
the unit sphere and the patterns are constant on each ray. Each measure must
give positive weight to every nonempty open set in its own space.

The result is conditional on the radiation model and a faithful linear representation
of its far fields. It gives a strict inequality for each admissible analyser. It
does not bound the supremum over all masks or address broadband collection.
-/

open Set Bornology MeasureTheory

namespace PhyslibQuantumOptics

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private theorem ae_smul_of_toLp_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → W} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    {c : ℂ} (heq : hf.toLp _ = c • hg.toLp _) : f =ᵐ[ν] c • g := by
  have h := hf.coeFn_toLp
  rw [heq] at h
  filter_upwards [h, Lp.coeFn_smul c (hg.toLp _), hg.coeFn_toLp] with x hx hs hgx
  exact hx.symm.trans (hs.trans (congrArg (c • ·) hgx))

/-- Proportional detector outputs in `L²` have the same complex ratio in every
component before the analyser, everywhere off the origin. -/
theorem eqOn_of_proportional_detector
    (hrank : 1 < Module.rank ℝ E) {F G : E → H}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {T : E → Submodule ℂ H}
    (hFT : ∀ᵐ x ∂μ.restrict U, F x ∈ T x) (hGT : ∀ᵐ x ∂μ.restrict U, G x ∈ T x)
    {D : E → H →ₗ[ℂ] W} (hD : ∀ᵐ x ∂μ.restrict U, ∀ v ∈ T x, D x v = 0 → v = 0)
    (h₁ : MemLp (fun x => D x (F x)) 2 μ) (h₂ : MemLp (fun x => D x (G x)) 2 μ)
    {c : ℂ} (heq : h₁.toLp _ = c • h₂.toLp _) :
    EqOn F (c • G) {0}ᶜ := by
  apply exterior_proportional_of_injective_analyser_on_ae hrank hF hG hU hne hU0 hFT hGT hD
  exact (ae_smul_of_toLp_eq h₁ h₂ heq).restrict

/-- Unit directions with the Euclidean norm in coordinates. -/
abbrev Directions (ι : Type*) [Fintype ι] := {u : ι → ℝ // sqNorm u = 1}

private theorem continuousOn_directions {ι : Type*} [Fintype ι] {F : (ι → ℝ) → H}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (U : Set (Directions ι)) :
    ContinuousOn (fun u : Directions ι => F u.val) U := by
  have away : MapsTo Subtype.val U ({0}ᶜ : Set (ι → ℝ)) := by
    intro u _ hz
    have hone := u.property
    change u.val = 0 at hz
    simp [hz, sqNorm] at hone
  exact hF.continuousOn.comp continuous_subtype_val.continuousOn away

private theorem eqOn_of_proportional_rays
    {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → H}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    (hFr : ∀ k, k ≠ 0 → F (direction k) = F k)
    (hGr : ∀ k, k ≠ 0 → G (direction k) = G k)
    {U : Set (Directions ι)} (hU : IsOpen U) (hne : U.Nonempty)
    {c : ℂ} (point : EqOn (fun u : Directions ι => F u.val) (fun u => c • G u.val) U) :
    EqOn F (c • G) {0}ᶜ := by
  have hrank : 1 < Module.rank ℝ (ι → ℝ) := one_lt_rank_pi (ι := ι) hcard
  refine eqOn_punctured_of_eqOn_open (E := ι → ℝ) (F := H) (c := c) (U := directionCone U)
    hrank hF hG (isOpen_directionCone (ι := ι) hU)
    (directionCone_nonempty (ι := ι) hne) (directionCone_subset_compl_zero U) ?_
  intro k ⟨hk, hku⟩
  change F k = c • G k
  rw [← hFr k hk, ← hGr k hk]
  exact @point ⟨direction k, sqNorm_direction hk⟩ hku

/-- For a detector integrating directly over the sphere, proportional outputs imply
proportional analytic extensions on every ray. The measure need only give positive
weight to each relatively open patch. -/
theorem eqOn_of_proportional_sphere_detector
    {ι : Type*} [Fintype ι] {ν : Measure (Directions ι)} [ν.IsOpenPosMeasure]
    (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → H}
    (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ)
    (hFr : ∀ k, k ≠ 0 → F (direction k) = F k)
    (hGr : ∀ k, k ≠ 0 → G (direction k) = G k)
    {U : Set (Directions ι)} (hU : IsOpen U) (hne : U.Nonempty)
    {T : Directions ι → Submodule ℂ H}
    (hFT : ∀ᵐ u ∂ν.restrict U, F u.val ∈ T u) (hGT : ∀ᵐ u ∂ν.restrict U, G u.val ∈ T u)
    {D : Directions ι → H →ₗ[ℂ] W}
    (hD : ∀ᵐ u ∂ν.restrict U, ∀ v ∈ T u, D u v = 0 → v = 0)
    (h₁ : MemLp (fun u => D u (F u.val)) 2 ν) (h₂ : MemLp (fun u => D u (G u.val)) 2 ν)
    {c : ℂ} (heq : h₁.toLp _ = c • h₂.toLp _) :
    EqOn F (c • G) {0}ᶜ := by
  have hu : (fun u : Directions ι => F u.val) =ᵐ[ν.restrict U]
      (fun u => c • G u.val) := by
    filter_upwards [hFT, hGT, hD, (ae_smul_of_toLp_eq h₁ h₂ heq).restrict (s := U)]
      with u hf hg hd he
    apply sub_eq_zero.mp
    apply hd _ ((T u).sub_mem hf ((T u).smul_mem c hg))
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr he
  exact eqOn_of_proportional_rays hcard hF hG hFr hGr hU hne
    (Measure.eqOn_open_of_ae_eq hu hU (continuousOn_directions hF U)
      ((continuousOn_directions hG U).const_smul c))

private theorem strict_of_detector {X A : Type*} [MeasurableSpace X] {ν : Measure X}
    [AddCommGroup A] [Module ℂ A] {a b : A}
    (sample : A → X → W) (hz : ∀ x, sample 0 x = 0)
    (h₁ : MemLp (sample a) 2 ν) (h₂ : MemLp (sample b) 2 ν)
    (separate : a ≠ 0 → ∀ c : ℂ, a ≠ c • b)
    (recover : ∀ c : ℂ, h₁.toLp _ = c • h₂.toLp _ → a = c • b) :
    ‖overlap (h₁.toLp _) (h₂.toLp _)‖ < 1 := by
  by_cases h : a = 0
  · have hdark : h₁.toLp _ = 0 := by
      apply Lp.ext
      refine h₁.coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero W 2 ν).symm)
      exact Filter.Eventually.of_forall fun x => by rw [h, hz]; rfl
    simp [hdark, overlap]
  rw [norm_overlap_comm]
  exact norm_overlap_lt_one_of_not_proportional fun c hc => separate h c (recover c hc)

/-- **Strict detector overlap for disjoint sources.** Let `pattern` represent the
model's far fields faithfully by functions on nonzero directions. For two outgoing
sources with disjoint closed bounded supports and a connected joint exterior,
analytic patterns and an analyser preserving the occupied subspace on an open
patch imply `|𝒪| < 1`. For a dark output the library defines overlap to be zero.
The optical interpretation as normalised overlap requires two nonzero outputs. -/
theorem RadiationModel.norm_overlap_detector_lt_one_of_disjoint
    {P V A : Type*} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] (R : RadiationModel P V A)
    {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : IsBounded K₁) (hK₂b : IsBounded K₂)
    (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
    {F₁ F₂ : P → V} (hF₁o : F₁ ∈ R.Outgoing) (hF₂o : F₂ ∈ R.Outgoing)
    (hF₁s : F₁ ∈ R.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ R.SourceFree K₂ᶜ)
    (pattern : A →ₗ[ℂ] E → H)
    (faithful : ∀ a b, EqOn (pattern a) (pattern b) {0}ᶜ → a = b)
    (hrank : 1 < Module.rank ℝ E)
    (hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ)
    (hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
    {T : E → Submodule ℂ H}
    (hFT : ∀ᵐ x ∂μ.restrict U, pattern (R.farField F₁) x ∈ T x)
    (hGT : ∀ᵐ x ∂μ.restrict U, pattern (R.farField F₂) x ∈ T x)
    {D : E → H →ₗ[ℂ] W} (hD : ∀ᵐ x ∂μ.restrict U, ∀ v ∈ T x, D x v = 0 → v = 0)
    (h₁ : MemLp (fun x => D x (pattern (R.farField F₁) x)) 2 μ)
    (h₂ : MemLp (fun x => D x (pattern (R.farField F₂) x)) 2 μ) :
    ‖overlap (h₁.toLp _) (h₂.toLp _)‖ < 1 := by
  apply strict_of_detector (a := R.farField F₁) (b := R.farField F₂)
    (fun a x => D x (pattern a x)) (by simp) h₁ h₂
    (R.farField_ne_smul_of_disjoint hK₁c hK₂c hK₁b hK₂b hdisj hconn hF₁o hF₂o hF₁s hF₂s)
  intro c hc
  apply faithful
  rw [map_smul]
  exact eqOn_of_proportional_detector hrank hF hG hU hne hU0 hFT hGT hD h₁ h₂ hc

/-- **Strict overlap on the unit sphere.** At one frequency, an analyser preserving
the occupied subspace almost everywhere on a relatively open patch cannot make
the angular `L²` overlap of these disjoint sources reach one. Both patterns must
extend analytically along rays, agree with their unit-direction values, and
represent the model's far fields faithfully. -/
theorem RadiationModel.norm_overlap_sphere_detector_lt_one_of_disjoint
    {ι : Type*} [Fintype ι] {ν : Measure (Directions ι)} [ν.IsOpenPosMeasure]
    {P V A : Type*} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] (R : RadiationModel P V A)
    {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : IsBounded K₁) (hK₂b : IsBounded K₂)
    (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
    {F₁ F₂ : P → V} (hF₁o : F₁ ∈ R.Outgoing) (hF₂o : F₂ ∈ R.Outgoing)
    (hF₁s : F₁ ∈ R.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ R.SourceFree K₂ᶜ)
    (pattern : A →ₗ[ℂ] (ι → ℝ) → H)
    (faithful : ∀ a b, EqOn (pattern a) (pattern b) {0}ᶜ → a = b)
    (hcard : 1 < Fintype.card ι)
    (hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ)
    (hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ)
    (hray : ∀ a k, k ≠ 0 → pattern a (direction k) = pattern a k)
    {U : Set (Directions ι)} (hU : IsOpen U) (hne : U.Nonempty)
    {T : Directions ι → Submodule ℂ H}
    (hFT : ∀ᵐ u ∂ν.restrict U, pattern (R.farField F₁) u.val ∈ T u)
    (hGT : ∀ᵐ u ∂ν.restrict U, pattern (R.farField F₂) u.val ∈ T u)
    {D : Directions ι → H →ₗ[ℂ] W}
    (hD : ∀ᵐ u ∂ν.restrict U, ∀ v ∈ T u, D u v = 0 → v = 0)
    (h₁ : MemLp (fun u => D u (pattern (R.farField F₁) u.val)) 2 ν)
    (h₂ : MemLp (fun u => D u (pattern (R.farField F₂) u.val)) 2 ν) :
    ‖overlap (h₁.toLp _) (h₂.toLp _)‖ < 1 := by
  apply strict_of_detector (a := R.farField F₁) (b := R.farField F₂)
    (fun a u => D u (pattern a u.val)) (by simp) h₁ h₂
    (R.farField_ne_smul_of_disjoint hK₁c hK₂c hK₁b hK₂b hdisj hconn hF₁o hF₂o hF₁s hF₂s)
  intro c hc
  apply faithful
  rw [map_smul]
  exact eqOn_of_proportional_sphere_detector hcard hF hG (hray _) (hray _)
    hU hne hFT hGT hD h₁ h₂ hc

end PhyslibQuantumOptics
