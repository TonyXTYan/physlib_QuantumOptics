# Abstract fixed-frequency radiation problem

Module `PhyslibQuantumOptics.Scattering.RadiationModel`, source [`PhyslibQuantumOptics/Scattering/RadiationModel.lean`](../../../PhyslibQuantumOptics/Scattering/RadiationModel.lean).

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

### `PhyslibQuantumOptics.RadiationModel`

Abstract fixed-frequency radiation problem of a linear medium, on space `P`,
field values `V`, far-field patterns `A`. Each field is an explicit modelling hypothesis.

```lean
structure PhyslibQuantumOptics.RadiationModel.{u_1, u_2, u_3} (P : Type u_1) (V : Type u_2) (A : Type u_3)
  [MetricSpace P] [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A] :
  Type (max (max u_1 u_2) u_3)
```

Definition:

```lean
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
```

### `PhyslibQuantumOptics.RadiationModel.uniqueness`

**Uniqueness.** In a connected space, a source-free outgoing field vanishes:
`poynting` gives zero far field, then Rellich + unique continuation on `Ω = univ`
(complement `∅`, bounded).

```lean
theorem PhyslibQuantumOptics.RadiationModel.uniqueness.{u_1, u_2, u_3} {P : Type u_1} {V : Type u_2}
  {A : Type u_3} [MetricSpace P] [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  (M : PhyslibQuantumOptics.RadiationModel P V A) [ConnectedSpace P] {W : P → V}
  (hWo : W ∈ M.Outgoing) (hWs : W ∈ M.SourceFree Set.univ) : W = 0
```

Hypotheses:

- `[ConnectedSpace P]`
- `hWo : W ∈ M.Outgoing`
- `hWs : W ∈ M.SourceFree Set.univ`

### `PhyslibQuantumOptics.RadiationModel.eqOn_zero_of_proportional_disjoint`

**Disjoint-support cut-and-glue no-go theorem.** Suppose two outgoing fields `F₁`, `F₂`
are source-free outside disjoint, closed, bounded supports `K₁`, `K₂` whose combined exterior
`(K₁ ∪ K₂)ᶜ` is connected. If their far fields are proportional (`farField F₁ = c • farField F₂`),
then `F₁` vanishes everywhere outside `K₁` and radiates nothing (`farField F₁ = 0`).

Proof: `D = F₁ - c • F₂` is outgoing, source-free on `(K₁ ∪ K₂)ᶜ`, and has zero far field, so
`rellich_ucp` gives `F₁ = c • F₂` on `(K₁ ∪ K₂)ᶜ = K₁ᶜ ∩ K₂ᶜ`. Gluing `F₁` on `K₁ᶜ` with
`c • F₂` on `K₁ ⊆ K₂ᶜ` produces a globally source-free outgoing field `W`, which vanishes by
`uniqueness`, forcing `EqOn F₁ 0 K₁ᶜ` and `farField F₁ = 0`.

```lean
theorem PhyslibQuantumOptics.RadiationModel.eqOn_zero_of_proportional_disjoint.{u_1, u_2, u_3}
  {P : Type u_1} {V : Type u_2} {A : Type u_3} [MetricSpace P] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup A] [Module ℂ A] (M : PhyslibQuantumOptics.RadiationModel P V A) [ConnectedSpace P]
  {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂) (hK₁b : Bornology.IsBounded K₁)
  (hK₂b : Bornology.IsBounded K₂) (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
  {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing) (hF₂o : F₂ ∈ M.Outgoing) (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ)
  (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ) {c : ℂ} (hfar : M.farField F₁ = c • M.farField F₂) :
  Set.EqOn F₁ 0 K₁ᶜ ∧ M.farField F₁ = 0
```

Hypotheses:

- `[ConnectedSpace P]`
- `hK₁c : IsClosed K₁`
- `hK₂c : IsClosed K₂`
- `hK₁b : Bornology.IsBounded K₁`
- `hK₂b : Bornology.IsBounded K₂`
- `hdisj : Disjoint K₁ K₂`
- `hconn : IsConnected (K₁ ∪ K₂)ᶜ`
- `hF₁o : F₁ ∈ M.Outgoing`
- `hF₂o : F₂ ∈ M.Outgoing`
- `hF₁s : F₁ ∈ M.SourceFree K₁ᶜ`
- `hF₂s : F₂ ∈ M.SourceFree K₂ᶜ`
- `hfar : M.farField F₁ = c • M.farField F₂`

### `PhyslibQuantumOptics.RadiationModel.farField_ne_smul_of_disjoint`

Contrapositive form: a radiating field (`farField F₁ ≠ 0`) from `K₁` cannot have a far field
proportional to that of a disjoint source `K₂`.

```lean
theorem PhyslibQuantumOptics.RadiationModel.farField_ne_smul_of_disjoint.{u_1, u_2, u_3} {P : Type u_1}
  {V : Type u_2} {A : Type u_3} [MetricSpace P] [AddCommGroup V] [Module ℂ V] [AddCommGroup A]
  [Module ℂ A] (M : PhyslibQuantumOptics.RadiationModel P V A) [ConnectedSpace P] {K₁ K₂ : Set P}
  (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂) (hK₁b : Bornology.IsBounded K₁)
  (hK₂b : Bornology.IsBounded K₂) (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
  {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing) (hF₂o : F₂ ∈ M.Outgoing) (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ)
  (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ) (hF₁ne : M.farField F₁ ≠ 0) (c : ℂ) :
  M.farField F₁ ≠ c • M.farField F₂
```

Hypotheses:

- `[ConnectedSpace P]`
- `hK₁c : IsClosed K₁`
- `hK₂c : IsClosed K₂`
- `hK₁b : Bornology.IsBounded K₁`
- `hK₂b : Bornology.IsBounded K₂`
- `hdisj : Disjoint K₁ K₂`
- `hconn : IsConnected (K₁ ∪ K₂)ᶜ`
- `hF₁o : F₁ ∈ M.Outgoing`
- `hF₂o : F₂ ∈ M.Outgoing`
- `hF₁s : F₁ ∈ M.SourceFree K₁ᶜ`
- `hF₂s : F₂ ∈ M.SourceFree K₂ᶜ`
- `hF₁ne : M.farField F₁ ≠ 0`

### `PhyslibQuantumOptics.RadiationModel.norm_overlap_farField_lt_one_of_disjoint`

**Strict overlap bound `|𝒪| < 1` for disjoint sources.** When the far-field space `A` is a
complex inner product space (e.g. `L²` of the sphere), a radiating field from `K₁` has normalised
far-field overlap strictly below `1` with any outgoing field from a disjoint source `K₂`.

```lean
theorem PhyslibQuantumOptics.RadiationModel.norm_overlap_farField_lt_one_of_disjoint.{u_1, u_2, u_3}
  {P : Type u_1} {V : Type u_2} {A : Type u_3} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V]
  [Module ℂ V] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  (M : PhyslibQuantumOptics.RadiationModel P V A) {K₁ K₂ : Set P} (hK₁c : IsClosed K₁)
  (hK₂c : IsClosed K₂) (hK₁b : Bornology.IsBounded K₁) (hK₂b : Bornology.IsBounded K₂)
  (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ) {F₁ F₂ : P → V} (hF₁o : F₁ ∈ M.Outgoing)
  (hF₂o : F₂ ∈ M.Outgoing) (hF₁s : F₁ ∈ M.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ M.SourceFree K₂ᶜ)
  (hF₁ne : M.farField F₁ ≠ 0) : ‖PhyslibQuantumOptics.overlap (M.farField F₁) (M.farField F₂)‖ < 1
```

Hypotheses:

- `[ConnectedSpace P]`
- `hK₁c : IsClosed K₁`
- `hK₂c : IsClosed K₂`
- `hK₁b : Bornology.IsBounded K₁`
- `hK₂b : Bornology.IsBounded K₂`
- `hdisj : Disjoint K₁ K₂`
- `hconn : IsConnected (K₁ ∪ K₂)ᶜ`
- `hF₁o : F₁ ∈ M.Outgoing`
- `hF₂o : F₂ ∈ M.Outgoing`
- `hF₁s : F₁ ∈ M.SourceFree K₁ᶜ`
- `hF₂s : F₂ ∈ M.SourceFree K₂ᶜ`
- `hF₁ne : M.farField F₁ ≠ 0`

### `PhyslibQuantumOptics.RadiationModel.trivialModel`

Sanity check that the hypotheses of `RadiationModel` are jointly satisfiable: the model whose
"source-free" fields are those vanishing on `U`. Its far field is zero, so it does not by itself
give an example of the radiating sources (`farField F₁ ≠ 0`) assumed in
`farField_ne_smul_of_disjoint`.

```lean
def PhyslibQuantumOptics.RadiationModel.trivialModel.{u_1, u_2, u_3} (P : Type u_1) (V : Type u_2)
  (A : Type u_3) [MetricSpace P] [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A] :
  PhyslibQuantumOptics.RadiationModel P V A
```

Definition:

```lean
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
```

### `PhyslibQuantumOptics.farField_eq_zero_of_energy`

The arithmetic inside `poynting`: if the outgoing flux equals `‖a‖²` (energy identity,
`a` the far field in `L²` of the sphere) and is `≤ 0` (passivity: flux `= −` absorbed power),
then `a = 0`.

```lean
theorem PhyslibQuantumOptics.farField_eq_zero_of_energy.{u_1} {A : Type u_1} [NormedAddCommGroup A] {a : A}
  {flux : ℝ} (hid : flux = ‖a‖ ^ 2) (hpass : flux ≤ 0) : a = 0
```

Hypotheses:

- `hid : flux = ‖a‖ ^ 2`
- `hpass : flux ≤ 0`
