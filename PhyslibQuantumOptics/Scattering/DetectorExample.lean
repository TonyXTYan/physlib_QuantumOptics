/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Scattering.Detector
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Two nonzero outputs in an abstract radiation model

A consistency example for the detector theorem. Each of two channels has a
designated source point. A source-free field is locally constant and has zero
amplitude in a channel at its source point, whenever that point belongs to the
source-free region. Thus globally source-free fields vanish. A constant in
one channel is source-free outside its own point and radiates into that channel.

The far field of a field constant outside a bounded set is its value there.
A linear extension defines the map on all fields, as `RadiationModel` requires.
A connected exterior forces local constants to agree, so the extension is
irrelevant on the exterior solutions. This example tests the abstract hypotheses.
It makes no claim about solutions of Maxwell's equations.
-/

open Set Bornology Filter MeasureTheory
open scoped Topology

namespace PhyslibQuantumOptics.DetectorExample

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Channels := EuclideanSpace ℂ (Fin 2)

private def site (i : Fin 2) : Space := if i = 0 then 0 else 1

private def free (U : Set Space) : Submodule ℂ (Space → Channels) where
  carrier := {F | (∀ x ∈ U, ∀ᶠ y in 𝓝 x, F y = F x) ∧ ∀ i, site i ∈ U → F (site i) i = 0}
  zero_mem' := ⟨fun _ _ => Eventually.of_forall fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF, f⟩ ⟨hG, g⟩
    constructor
    · intro x hx
      filter_upwards [hF x hx, hG x hx] with y hy hy'
      simp only [Pi.add_apply, hy, hy']
    · intro i hi
      simp [f i hi, g i hi]
  smul_mem' := by
    rintro c F ⟨hF, f⟩
    constructor
    · intro x hx
      filter_upwards [hF x hx] with y hy
      simp only [Pi.smul_apply, hy]
    · intro i hi
      simp [f i hi]

private theorem agree {U : Set Space} (hU : IsConnected U) {F : Space → Channels}
    (hF : F ∈ free U) {x y : Space} (hx : x ∈ U) (hy : y ∈ U) : F x = F y := by
  let := isConnected_iff_connectedSpace.mp hU
  have hc : IsLocallyConstant (fun u : U => F u) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun u =>
      (continuous_subtype_val.tendsto u).eventually (hF.1 u u.2)
  exact hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

private def constGerm : Channels →ₗ[ℂ] Germ (cobounded Space) Channels where
  toFun := Germ.const
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def far : (Space → Channels) →ₗ[ℂ] Channels :=
  constGerm.leftInverse.comp
    ({ toFun := Germ.ofFun
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Space → Channels) →ₗ[ℂ] Germ (cobounded Space) Channels)

private theorem far_const (c : Channels) : far (fun _ => c) = c :=
  LinearMap.leftInverse_apply_of_inj (f := constGerm)
    (LinearMap.ker_eq_bot.mpr fun _ _ h => Germ.const_inj.mp h) c

private theorem far_congr {F G : Space → Channels} {S : Set Space}
    (hb : IsBounded S) (he : EqOn F G Sᶜ) : far F = far G :=
  congrArg constGerm.leftInverse (Germ.coe_eq.mpr
    (Filter.mem_of_superset (isBounded_def.mp hb) fun _ hx => he hx))

/-- A model of the radiation axioms with two sites and two independent channels. -/
def twoSites : RadiationModel Space Channels Channels where
  SourceFree := free
  Outgoing := ⊤
  farField := far
  sourceFree_mono := fun _ h _ hF =>
    ⟨fun x hx => hF.1 x (h hx), fun i hi => hF.2 i (h hi)⟩
  sourceFree_congr := by
    intro U F G hU he hF
    constructor
    · intro x hx
      filter_upwards [hU.mem_nhds hx, hF.1 x hx] with y hy h
      exact (he hy).symm.trans (h.trans (he hx))
    · exact fun i hi => by rw [← he hi, hF.2 i hi]
  sourceFree_union := fun _ _ hF hG =>
    ⟨fun x hx => hx.elim (hF.1 x) (hG.1 x), fun i hi => hi.elim (hF.2 i) (hG.2 i)⟩
  outgoing_congr := fun _ _ _ => Submodule.mem_top
  farField_congr := fun hb he => far_congr hb he
  poynting := by
    intro F _ hF
    have hz : F = 0 := by
      ext x i
      rw [agree isConnected_univ hF (mem_univ x) (mem_univ (site i))]
      exact hF.2 i (mem_univ _)
    rw [hz, map_zero]
  rellich_ucp := by
    intro U F _ hU hb _ hF hz x hx
    have h : EqOn F (fun _ => F x) Uᶜᶜ := by
      rw [compl_compl]
      exact fun _ hy => agree hU hF hy hx
    exact (far_const (F x)).symm.trans ((far_congr hb h).symm.trans hz)

private def channel (i : Fin 2) : Channels := EuclideanSpace.single i 1

private theorem channel_free (i : Fin 2) :
    (fun _ => channel i) ∈ twoSites.SourceFree {site i}ᶜ := by
  refine ⟨fun _ _ => Eventually.of_forall fun _ => rfl, fun j hj => ?_⟩
  have h : j ≠ i := fun e => hj (e ▸ rfl)
  simp [channel, h]

private def patch := Metric.ball (1 : Space) 1

private theorem open_patch : IsOpen patch := Metric.isOpen_ball

private theorem finite_patch : volume patch ≠ ⊤ := measure_ball_lt_top.ne

open scoped Classical in
private def mask (x : Space) : Channels →ₗ[ℂ] Channels :=
  if x ∈ patch then LinearMap.id else 0

/-- The field on an open ball away from the origin, with the common mask
blocking everything outside the ball. -/
def output (i : Fin 2) : Lp Channels 2 (volume : Measure Space) :=
  indicatorConstLp 2 open_patch.measurableSet finite_patch (channel i)

/-- Each channel has positive detected power. -/
theorem output_ne_zero (i : Fin 2) : output i ≠ 0 := by
  have hp : 0 < volume.real patch :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' finite_patch
  have hc : channel i ≠ 0 := by
    intro h
    have e := congrArg (fun v : Channels => v i) h
    simp [channel] at e
  apply norm_pos_iff.mp
  rw [output, norm_indicatorConstLp (by norm_num) (by norm_num)]
  exact mul_pos (norm_pos_iff.mpr hc) (Real.rpow_pos_of_pos hp _)

/-- The detector theorem applies to these two illuminated channels, one
from each point, after the same aperture. -/
theorem output_overlap_lt_one : ‖overlap (output 0) (output 1)‖ < 1 := by
  let P : Channels →ₗ[ℂ] Space → Channels := LinearMap.const
  let F (i : Fin 2) := fun _ : Space => channel i
  have hP (i : Fin 2) : P (twoSites.farField (F i)) = fun _ => channel i := by
    change P (far (fun _ => channel i)) = _
    rw [far_const]
    rfl
  have analytic (i : Fin 2) : AnalyticOnNhd ℝ (P (twoSites.farField (F i))) {0}ᶜ := by
    rw [hP]
    exact fun _ _ => analyticAt_const
  have rep (i : Fin 2) : (fun x => mask x (P (twoSites.farField (F i)) x)) =
      patch.indicator (fun _ => channel i) := by
    rw [hP]
    funext x
    by_cases hx : x ∈ patch <;> simp [mask, hx]
  have sq (i : Fin 2) : MemLp (fun x => mask x (P (twoSites.farField (F i)) x)) 2 volume := by
    rw [rep]
    exact memLp_indicator_const _ open_patch.measurableSet.nullMeasurableSet _ (.inr finite_patch)
  have out (i : Fin 2) : output i = (sq i).toLp _ := by
    unfold output indicatorConstLp
    rw [MemLp.toLp_eq_toLp_iff]
    exact EventuallyEq.of_eq (rep i).symm
  have inj : ∀ᵐ x ∂volume.restrict patch, ∀ v ∈ (⊤ : Submodule ℂ Channels), mask x v = 0 → v = 0 := by
    filter_upwards [ae_restrict_mem open_patch.measurableSet] with x hx
    simp [mask, hx]
  have hzero : patch ⊆ {0}ᶜ := by
    rintro x hx rfl
    simp [patch, Metric.mem_ball] at hx
  have disj : Disjoint ({site 0} : Set Space) {site 1} := by simp [site]
  have conn : IsConnected ({site 0} ∪ {site 1} : Set Space)ᶜ :=
    Set.Countable.isConnected_compl_of_one_lt_rank one_lt_rank_pi_fin_three
      ((countable_singleton _).union (countable_singleton _))
  rw [out 0, out 1]
  exact twoSites.norm_overlap_detector_lt_one_of_disjoint
    isClosed_singleton isClosed_singleton isBounded_singleton isBounded_singleton
    disj conn (F₁ := F 0) (F₂ := F 1) Submodule.mem_top Submodule.mem_top
    (channel_free 0) (channel_free 1) P
    (fun _ _ e => e (show (1 : Space) ∈ ({0}ᶜ : Set Space) by simp))
    one_lt_rank_pi_fin_three (analytic 0) (analytic 1) open_patch
    ⟨1, Metric.mem_ball_self zero_lt_one⟩ hzero (T := fun _ => ⊤)
    (Eventually.of_forall fun _ => Submodule.mem_top)
    (Eventually.of_forall fun _ => Submodule.mem_top) inj (sq 0) (sq 1)

end

end PhyslibQuantumOptics.DetectorExample
