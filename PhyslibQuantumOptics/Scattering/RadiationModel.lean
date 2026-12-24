/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded
import PhyslibQuantumOptics.ModeOverlap.Overlap

/-!
# Abstract fixed-frequency radiation problem

The PDE content (field equations of a linear medium) is not formalised here. It enters through
`RadiationModel`, whose fields are the standard facts of scattering theory, stated as explicit
hypotheses:

* `sourceFree_mono`, `sourceFree_congr`, `sourceFree_union` : the field equations are local
  (a solution on `U` restricts to `U' ⊆ U`; it depends only on values on `U`; solutions on two
  open sets glue). True for any local differential equation.
* `outgoing_congr`, `farField_congr` : the radiation condition and the far field only see the
  field outside a bounded set.
* `poynting` (energy balance + passivity) : a source-free outgoing field has zero far field.
  The arithmetic step from the energy identity and passivity is `farField_eq_zero_of_energy`.
* `rellich_ucp` (Rellich's lemma + unique continuation) : an outgoing field, source-free on an
  open connected set with bounded complement and with zero far field, vanishes there.

Proved here from those hypotheses:
* `RadiationModel.uniqueness` : a source-free outgoing field in a connected space vanishes;
* `RadiationModel.eqOn_zero_of_proportional_disjoint`, `RadiationModel.farField_ne_smul_of_disjoint`,
  and `RadiationModel.norm_overlap_farField_lt_one_of_disjoint` : the abstract disjoint-support
  cut-and-glue no-go theorem (using all five locality fields together with `rellich_ucp` and
  `poynting`), showing that two disjoint bounded sources cannot have proportional nonzero far
  fields (hence `|𝒪| < 1`);
* `RadiationModel.trivialModel` : the hypotheses are jointly satisfiable.

Unique continuation is proved for the free-space Helmholtz equation in `Helmholtz.lean`, but no
concrete `RadiationModel` instance is built from it yet: that also needs Rellich's lemma, the
Sommerfeld/Silver–Müller radiation condition, and interface unique continuation for material media.
-/

open Set Bornology

namespace PhyslibQuantumOptics

/-- Abstract fixed-frequency radiation problem of a linear medium, on space `P`,
field values `V`, far-field patterns `A`. Each field is an explicit modelling hypothesis. -/
structure RadiationModel (P V A : Type*) [MetricSpace P] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] where
  /-- Fields solving the source-free equations of the medium on `U`. -/
  SourceFree : Set P → Submodule ℂ (P → V)
  /-- Fields obeying the outgoing radiation condition. -/
  Outgoing : Submodule ℂ (P → V)
  /-- Far-field pattern. -/
  farField : (P → V) →ₗ[ℂ] A
  sourceFree_mono : ∀ {U U' : Set P}, IsOpen U' → U' ⊆ U → SourceFree U ≤ SourceFree U'
  sourceFree_congr : ∀ {U : Set P} {W W' : P → V}, IsOpen U → EqOn W W' U →
    W ∈ SourceFree U → W' ∈ SourceFree U
  sourceFree_union : ∀ {U U' : Set P} {W : P → V}, IsOpen U → IsOpen U' →
    W ∈ SourceFree U → W ∈ SourceFree U' → W ∈ SourceFree (U ∪ U')
  outgoing_congr : ∀ {W W' : P → V} {S : Set P}, IsBounded S → EqOn W W' Sᶜ →
    W ∈ Outgoing → W' ∈ Outgoing
  farField_congr : ∀ {W W' : P → V} {S : Set P}, IsBounded S → EqOn W W' Sᶜ →
    farField W = farField W'
  /-- Energy balance + passivity: a source-free outgoing field radiates nothing. -/
  poynting : ∀ {W : P → V}, W ∈ Outgoing → W ∈ SourceFree univ → farField W = 0
  /-- Rellich's lemma + unique continuation through a connected exterior. -/
  rellich_ucp : ∀ {Ω : Set P} {F : P → V}, IsOpen Ω → IsConnected Ω → IsBounded Ωᶜ →
    F ∈ Outgoing → F ∈ SourceFree Ω → farField F = 0 → EqOn F 0 Ω

namespace RadiationModel

section

variable {P V A : Type*} [MetricSpace P] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] (M : RadiationModel P V A)

/-- **Uniqueness.** In a connected space, a source-free outgoing field vanishes:
`poynting` gives zero far field, then Rellich + unique continuation on `Ω = univ`
(complement `∅`, bounded). -/
theorem uniqueness [ConnectedSpace P] {W : P → V} (hWo : W ∈ M.Outgoing)
    (hWs : W ∈ M.SourceFree univ) : W = 0 :=
  funext fun x => M.rellich_ucp isOpen_univ isConnected_univ (by simp) hWo hWs
    (M.poynting hWo hWs) (mem_univ x)

/-- **Disjoint-support cut-and-glue no-go theorem.** Suppose two outgoing fields `F₁`, `F₂`
are source-free outside disjoint, closed, bounded supports `K₁`, `K₂` whose combined exterior
`(K₁ ∪ K₂)ᶜ` is connected. If their far fields are proportional (`farField F₁ = c • farField F₂`),
then `F₁` vanishes everywhere outside `K₁` and radiates nothing (`farField F₁ = 0`).

Proof: `D = F₁ - c • F₂` is outgoing, source-free on `(K₁ ∪ K₂)ᶜ`, and has zero far field, so
`rellich_ucp` gives `F₁ = c • F₂` on `(K₁ ∪ K₂)ᶜ = K₁ᶜ ∩ K₂ᶜ`. Gluing `F₁` on `K₁ᶜ` with
`c • F₂` on `K₁ ⊆ K₂ᶜ` produces a globally source-free outgoing field `W`, which vanishes by
`uniqueness`, forcing `EqOn F₁ 0 K₁ᶜ` and `farField F₁ = 0`. -/
theorem eqOn_zero_of_proportional_disjoint [ConnectedSpace P]
    {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : IsBounded K₁) (hK₂b : IsBounded K₂)
    (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
    {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing) (hF₂o : F₂ ∈ M.Outgoing)
    (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ)
    {c : ℂ} (hfar : M.farField F₁ = c • M.farField F₂) :
    EqOn F₁ 0 K₁ᶜ ∧ M.farField F₁ = 0 := by
  classical
  have hΩo : IsOpen (K₁ ∪ K₂)ᶜ := (hK₁c.union hK₂c).isOpen_compl
  have hΩb : IsBounded ((K₁ ∪ K₂)ᶜ)ᶜ := by simpa [compl_compl] using hK₁b.union hK₂b
  have hsub₁ : (K₁ ∪ K₂)ᶜ ⊆ K₁ᶜ := compl_subset_compl.2 subset_union_left
  have hsub₂ : (K₁ ∪ K₂)ᶜ ⊆ K₂ᶜ := compl_subset_compl.2 subset_union_right
  have hDo : F₁ - c • F₂ ∈ M.Outgoing :=
    M.Outgoing.sub_mem hF₁o (M.Outgoing.smul_mem c hF₂o)
  have hDs : F₁ - c • F₂ ∈ M.SourceFree (K₁ ∪ K₂)ᶜ :=
    (M.SourceFree (K₁ ∪ K₂)ᶜ).sub_mem
      (M.sourceFree_mono hΩo hsub₁ hF₁s)
      ((M.SourceFree (K₁ ∪ K₂)ᶜ).smul_mem c (M.sourceFree_mono hΩo hsub₂ hF₂s))
  have hDfar : M.farField (F₁ - c • F₂) = 0 := by
    rw [map_sub, map_smul, hfar, sub_self]
  have hDeq : EqOn (F₁ - c • F₂) 0 (K₁ ∪ K₂)ᶜ :=
    M.rellich_ucp hΩo hconn hΩb hDo hDs hDfar
  let W : P → V := fun x => if x ∈ K₁ᶜ then F₁ x else (c • F₂) x
  have hW₁ : EqOn W F₁ K₁ᶜ := fun _ hx => ite_eq_left hx
  have hW₂ : EqOn W (c • F₂) K₂ᶜ := by
    intro x hx₂
    by_cases hx₁ : x ∈ K₁ᶜ
    · have hmem : x ∈ (K₁ ∪ K₂)ᶜ := by
        rw [compl_union]; exact ⟨hx₁, hx₂⟩
      have h0 : F₁ x - (c • F₂) x = 0 := hDeq hmem
      exact (ite_eq_left hx₁).trans (sub_eq_zero.1 h0)
    · exact ite_eq_right hx₁
  have hWs₁ : W ∈ M.SourceFree K₁ᶜ :=
    M.sourceFree_congr hK₁c.isOpen_compl hW₁.symm hF₁s
  have hWs₂ : W ∈ M.SourceFree K₂ᶜ :=
    M.sourceFree_congr hK₂c.isOpen_compl hW₂.symm ((M.SourceFree K₂ᶜ).smul_mem c hF₂s)
  have huniv : K₁ᶜ ∪ K₂ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx₁ : x ∈ K₁
    · exact Or.inr (Set.disjoint_left.1 hdisj hx₁)
    · exact Or.inl hx₁
  have hWs : W ∈ M.SourceFree univ := by
    rw [← huniv]
    exact M.sourceFree_union hK₁c.isOpen_compl hK₂c.isOpen_compl hWs₁ hWs₂
  have hWo : W ∈ M.Outgoing := M.outgoing_congr hK₁b hW₁.symm hF₁o
  have hW0 : W = 0 := M.uniqueness hWo hWs
  refine ⟨?_, ?_⟩
  · intro x hx
    calc
      F₁ x = W x := (hW₁ hx).symm
      _ = 0 := by simp [hW0]
  · calc
      M.farField F₁ = M.farField W := M.farField_congr hK₁b hW₁.symm
      _ = 0 := by rw [hW0, map_zero]

/-- Contrapositive form: a radiating field (`farField F₁ ≠ 0`) from `K₁` cannot have a far field
proportional to that of a disjoint source `K₂`. -/
theorem farField_ne_smul_of_disjoint [ConnectedSpace P]
    {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : IsBounded K₁) (hK₂b : IsBounded K₂)
    (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
    {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing) (hF₂o : F₂ ∈ M.Outgoing)
    (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ)
    (hF₁ne : M.farField F₁ ≠ 0) (c : ℂ) :
    M.farField F₁ ≠ c • M.farField F₂ :=
  fun hfar => hF₁ne (M.eqOn_zero_of_proportional_disjoint hK₁c hK₂c hK₁b hK₂b hdisj hconn
    hF₁o hF₂o hF₁s hF₂s hfar).2

end

/-- **Strict overlap bound `|𝒪| < 1` for disjoint sources.** When the far-field space `A` is a
complex inner product space (e.g. `L²` of the sphere), a radiating field from `K₁` has normalised
far-field overlap strictly below `1` with any outgoing field from a disjoint source `K₂`. -/
theorem norm_overlap_farField_lt_one_of_disjoint
    {P V A : Type*} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] (M : RadiationModel P V A)
    {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂)
    (hK₁b : IsBounded K₁) (hK₂b : IsBounded K₂)
    (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
    {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing) (hF₂o : F₂ ∈ M.Outgoing)
    (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ)
    (hF₁ne : M.farField F₁ ≠ 0) :
    ‖overlap (M.farField F₁) (M.farField F₂)‖ < 1 := by
  rw [norm_overlap_comm]
  exact norm_overlap_lt_one_of_not_proportional
    (M.farField_ne_smul_of_disjoint hK₁c hK₂c hK₁b hK₂b hdisj hconn hF₁o hF₂o hF₁s hF₂s hF₁ne)

/-- Sanity check that the hypotheses of `RadiationModel` are jointly satisfiable: the model whose
"source-free" fields are those vanishing on `U`. Its far field is zero, so it does not by itself
give an example of the radiating sources (`farField F₁ ≠ 0`) assumed in
`farField_ne_smul_of_disjoint`. -/
def trivialModel (P V A : Type*) [MetricSpace P] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] : RadiationModel P V A where
  SourceFree U :=
    { carrier := {W | ∀ x ∈ U, W x = 0}
      add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c W hW x hx => by simp [hW x hx] }
  Outgoing := ⊤
  farField := 0
  sourceFree_mono := fun _ h _ hW x hx => hW x (h hx)
  sourceFree_congr := fun _ h hW x hx => (h hx).symm.trans (hW x hx)
  sourceFree_union := fun _ _ h₁ h₂ x hx => hx.elim (h₁ x) (h₂ x)
  outgoing_congr := fun _ _ _ => Submodule.mem_top
  farField_congr := fun _ _ => rfl
  poynting := fun _ _ => rfl
  rellich_ucp := fun _ _ _ _ hF _ x hx => hF x hx

end RadiationModel

/-- The arithmetic inside `poynting`: if the outgoing flux equals `‖a‖²` (energy identity,
`a` the far field in `L²` of the sphere) and is `≤ 0` (passivity: flux `= −` absorbed power),
then `a = 0`. -/
theorem farField_eq_zero_of_energy {A : Type*} [NormedAddCommGroup A] {a : A} {flux : ℝ}
    (hid : flux = ‖a‖ ^ 2) (hpass : flux ≤ 0) : a = 0 := by
  have : ‖a‖ ^ 2 ≤ 0 := hid ▸ hpass
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))

end PhyslibQuantumOptics
