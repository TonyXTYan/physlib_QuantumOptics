/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded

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

Only `poynting` and `rellich_ucp` are used here (in `uniqueness`). The five locality fields are
part of the model for downstream arguments that cut and glue fields (e.g. a no-go theorem for
mode matching); `trivialModel` shows they are consistent with the rest. Unique continuation is
proved for the free-space Helmholtz equation in `Helmholtz.lean`, but no concrete
`RadiationModel` instance is built from it yet: that also needs Rellich's lemma and the
Sommerfeld radiation condition.

Proved here: the uniqueness lemma (a source-free outgoing field in a connected space vanishes),
and that the hypotheses are jointly satisfiable (`trivialModel`). Unique continuation for the
free-space Helmholtz equation is proved in `PhyslibQuantumOptics.Analysis.Helmholtz`.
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
  /-- (S1) Rellich + (S3) unique continuation through a connected exterior. -/
  rellich_ucp : ∀ {Ω : Set P} {F : P → V}, IsOpen Ω → IsConnected Ω → IsBounded Ωᶜ →
    F ∈ Outgoing → F ∈ SourceFree Ω → farField F = 0 → EqOn F 0 Ω

namespace RadiationModel

variable {P V A : Type*} [MetricSpace P] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] (M : RadiationModel P V A)

/-- **Uniqueness.** In a connected space, a source-free outgoing field vanishes:
`poynting` gives zero far field, then Rellich + unique continuation on `Ω = univ`
(complement `∅`, bounded). -/
theorem uniqueness [ConnectedSpace P] {W : P → V} (hWo : W ∈ M.Outgoing)
    (hWs : W ∈ M.SourceFree univ) : W = 0 :=
  funext fun x => M.rellich_ucp isOpen_univ isConnected_univ (by simp) hWo hWs
    (M.poynting hWo hWs) (mem_univ x)

/-- Sanity check that the hypotheses of `RadiationModel` are jointly satisfiable (results built
on it are not vacuous): the model whose "source-free" fields are those vanishing on `U`. -/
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
