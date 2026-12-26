# Overlap after a common aperture at one frequency

Module `PhyslibQuantumOptics.Scattering.Detector`, source [`PhyslibQuantumOptics/Scattering/Detector.lean`](../../../PhyslibQuantumOptics/Scattering/Detector.lean).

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

### `PhyslibQuantumOptics.eqOn_of_proportional_detector`

Proportional detector outputs in `L²` have the same complex ratio in every
component before the analyser, everywhere off the origin.

```lean
theorem PhyslibQuantumOptics.eqOn_of_proportional_detector.{u_1, u_2, u_3} {E : Type u_1} {H : Type u_2}
  {W : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hrank : 1 < Module.rank ℝ E) {F G : E → H}
  (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ) {U : Set E} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {T : E → Submodule ℂ H}
  (hFT : ∀ᵐ (x : E) ∂μ.restrict U, F x ∈ T x) (hGT : ∀ᵐ (x : E) ∂μ.restrict U, G x ∈ T x)
  {D : E → H →ₗ[ℂ] W} (hD : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (D x) v = 0 → v = 0)
  (h₁ : MeasureTheory.MemLp (fun x => (D x) (F x)) 2 μ)
  (h₂ : MeasureTheory.MemLp (fun x => (D x) (G x)) 2 μ) {c : ℂ}
  (heq :
    MeasureTheory.MemLp.toLp (fun x => (D x) (F x)) h₁ =
      c • MeasureTheory.MemLp.toLp (fun x => (D x) (G x)) h₂) :
  Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `[μ.IsOpenPosMeasure]`
- `hrank : 1 < Module.rank ℝ E`
- `hF : AnalyticOnNhd ℝ F {0}ᶜ`
- `hG : AnalyticOnNhd ℝ G {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hFT : ∀ᵐ (x : E) ∂μ.restrict U, F x ∈ T x`
- `hGT : ∀ᵐ (x : E) ∂μ.restrict U, G x ∈ T x`
- `hD : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (D x) v = 0 → v = 0`
- `h₁ : MeasureTheory.MemLp (fun x => (D x) (F x)) 2 μ`
- `h₂ : MeasureTheory.MemLp (fun x => (D x) (G x)) 2 μ`
- `heq : MeasureTheory.MemLp.toLp (fun x => (D x) (F x)) h₁ = c • MeasureTheory.MemLp.toLp (fun x => (D x) (G x)) h₂`

### `PhyslibQuantumOptics.Directions`

Unit directions with the Euclidean norm in coordinates.

```lean
abbrev PhyslibQuantumOptics.Directions.{u_4} (ι : Type u_4) [Fintype ι] : Type u_4
```

Definition:

```lean
abbrev Directions (ι : Type*) [Fintype ι] := {u : ι → ℝ // sqNorm u = 1}
```

### `PhyslibQuantumOptics.eqOn_of_proportional_sphere_detector`

For a detector integrating directly over the sphere, proportional outputs imply
proportional analytic extensions on every ray. The measure need only give positive
weight to each relatively open patch.

```lean
theorem PhyslibQuantumOptics.eqOn_of_proportional_sphere_detector.{u_2, u_3, u_4} {H : Type u_2}
  {W : Type u_3} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {ι : Type u_4} [Fintype ι]
  {ν : MeasureTheory.Measure (PhyslibQuantumOptics.Directions ι)} [ν.IsOpenPosMeasure]
  (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → H} (hF : AnalyticOnNhd ℝ F {0}ᶜ)
  (hG : AnalyticOnNhd ℝ G {0}ᶜ)
  (hFr : ∀ (k : ι → ℝ), k ≠ 0 → F (PhyslibQuantumOptics.direction k) = F k)
  (hGr : ∀ (k : ι → ℝ), k ≠ 0 → G (PhyslibQuantumOptics.direction k) = G k)
  {U : Set (PhyslibQuantumOptics.Directions ι)} (hU : IsOpen U) (hne : U.Nonempty)
  {T : PhyslibQuantumOptics.Directions ι → Submodule ℂ H}
  (hFT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, F ↑u ∈ T u)
  (hGT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, G ↑u ∈ T u)
  {D : PhyslibQuantumOptics.Directions ι → H →ₗ[ℂ] W}
  (hD : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, ∀ v ∈ T u, (D u) v = 0 → v = 0)
  (h₁ : MeasureTheory.MemLp (fun u => (D u) (F ↑u)) 2 ν)
  (h₂ : MeasureTheory.MemLp (fun u => (D u) (G ↑u)) 2 ν) {c : ℂ}
  (heq :
    MeasureTheory.MemLp.toLp (fun u => (D u) (F ↑u)) h₁ =
      c • MeasureTheory.MemLp.toLp (fun u => (D u) (G ↑u)) h₂) :
  Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `[ν.IsOpenPosMeasure]`
- `hcard : 1 < Fintype.card ι`
- `hF : AnalyticOnNhd ℝ F {0}ᶜ`
- `hG : AnalyticOnNhd ℝ G {0}ᶜ`
- `hFr : ∀ (k : ι → ℝ), k ≠ 0 → F (PhyslibQuantumOptics.direction k) = F k`
- `hGr : ∀ (k : ι → ℝ), k ≠ 0 → G (PhyslibQuantumOptics.direction k) = G k`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hFT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, F ↑u ∈ T u`
- `hGT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, G ↑u ∈ T u`
- `hD : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, ∀ v ∈ T u, (D u) v = 0 → v = 0`
- `h₁ : MeasureTheory.MemLp (fun u => (D u) (F ↑u)) 2 ν`
- `h₂ : MeasureTheory.MemLp (fun u => (D u) (G ↑u)) 2 ν`
- `heq : MeasureTheory.MemLp.toLp (fun u => (D u) (F ↑u)) h₁ = c • MeasureTheory.MemLp.toLp (fun u => (D u) (G ↑u)) h₂`

### `PhyslibQuantumOptics.RadiationModel.norm_overlap_detector_lt_one_of_disjoint`

**Strict detector overlap for disjoint sources.** Let `pattern` represent the
model's far fields faithfully by functions on nonzero directions. For two outgoing
sources with disjoint closed bounded supports and a connected joint exterior,
analytic patterns and an analyser preserving the occupied subspace on an open
patch imply `|𝒪| < 1`. For a dark output the library defines overlap to be zero.
The optical interpretation as normalised overlap requires two nonzero outputs.

```lean
theorem PhyslibQuantumOptics.RadiationModel.norm_overlap_detector_lt_one_of_disjoint.{u_1, u_2, u_3, u_4,
    u_5, u_6}
  {E : Type u_1} {H : Type u_2} {W : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [μ.IsOpenPosMeasure] [NormedAddCommGroup H]
  [NormedSpace ℂ H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type u_4} {V : Type u_5}
  {A : Type u_6} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V] [Module ℂ V] [AddCommGroup A]
  [Module ℂ A] (R : PhyslibQuantumOptics.RadiationModel P V A) {K₁ K₂ : Set P} (hK₁c : IsClosed K₁)
  (hK₂c : IsClosed K₂) (hK₁b : Bornology.IsBounded K₁) (hK₂b : Bornology.IsBounded K₂)
  (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ) {F₁ F₂ : P → V} (hF₁o : F₁ ∈ R.Outgoing)
  (hF₂o : F₂ ∈ R.Outgoing) (hF₁s : F₁ ∈ R.SourceFree K₁ᶜ) (hF₂s : F₂ ∈ R.SourceFree K₂ᶜ)
  (pattern : A →ₗ[ℂ] E → H) (faithful : ∀ (a b : A), Set.EqOn (pattern a) (pattern b) {0}ᶜ → a = b)
  (hrank : 1 < Module.rank ℝ E) (hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ)
  (hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ) {U : Set E} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {T : E → Submodule ℂ H}
  (hFT : ∀ᵐ (x : E) ∂μ.restrict U, pattern (R.farField F₁) x ∈ T x)
  (hGT : ∀ᵐ (x : E) ∂μ.restrict U, pattern (R.farField F₂) x ∈ T x) {D : E → H →ₗ[ℂ] W}
  (hD : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (D x) v = 0 → v = 0)
  (h₁ : MeasureTheory.MemLp (fun x => (D x) (pattern (R.farField F₁) x)) 2 μ)
  (h₂ : MeasureTheory.MemLp (fun x => (D x) (pattern (R.farField F₂) x)) 2 μ) :
  ‖PhyslibQuantumOptics.overlap
        (MeasureTheory.MemLp.toLp (fun x => (D x) (pattern (R.farField F₁) x)) h₁)
        (MeasureTheory.MemLp.toLp (fun x => (D x) (pattern (R.farField F₂) x)) h₂)‖ <
    1
```

Hypotheses:

- `[μ.IsOpenPosMeasure]`
- `[ConnectedSpace P]`
- `hK₁c : IsClosed K₁`
- `hK₂c : IsClosed K₂`
- `hK₁b : Bornology.IsBounded K₁`
- `hK₂b : Bornology.IsBounded K₂`
- `hdisj : Disjoint K₁ K₂`
- `hconn : IsConnected (K₁ ∪ K₂)ᶜ`
- `hF₁o : F₁ ∈ R.Outgoing`
- `hF₂o : F₂ ∈ R.Outgoing`
- `hF₁s : F₁ ∈ R.SourceFree K₁ᶜ`
- `hF₂s : F₂ ∈ R.SourceFree K₂ᶜ`
- `faithful : ∀ (a b : A), Set.EqOn (pattern a) (pattern b) {0}ᶜ → a = b`
- `hrank : 1 < Module.rank ℝ E`
- `hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ`
- `hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hFT : ∀ᵐ (x : E) ∂μ.restrict U, pattern (R.farField F₁) x ∈ T x`
- `hGT : ∀ᵐ (x : E) ∂μ.restrict U, pattern (R.farField F₂) x ∈ T x`
- `hD : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (D x) v = 0 → v = 0`
- `h₁ : MeasureTheory.MemLp (fun x => (D x) (pattern (R.farField F₁) x)) 2 μ`
- `h₂ : MeasureTheory.MemLp (fun x => (D x) (pattern (R.farField F₂) x)) 2 μ`

### `PhyslibQuantumOptics.RadiationModel.norm_overlap_sphere_detector_lt_one_of_disjoint`

**Strict overlap on the unit sphere.** At one frequency, an analyser preserving
the occupied subspace almost everywhere on a relatively open patch cannot make
the angular `L²` overlap of these disjoint sources reach one. Both patterns must
extend analytically along rays, agree with their unit-direction values, and
represent the model's far fields faithfully.

```lean
theorem PhyslibQuantumOptics.RadiationModel.norm_overlap_sphere_detector_lt_one_of_disjoint.{u_2, u_3, u_4,
    u_5, u_6, u_7}
  {H : Type u_2} {W : Type u_3} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {ι : Type u_4} [Fintype ι]
  {ν : MeasureTheory.Measure (PhyslibQuantumOptics.Directions ι)} [ν.IsOpenPosMeasure]
  {P : Type u_5} {V : Type u_6} {A : Type u_7} [MetricSpace P] [ConnectedSpace P] [AddCommGroup V]
  [Module ℂ V] [AddCommGroup A] [Module ℂ A] (R : PhyslibQuantumOptics.RadiationModel P V A)
  {K₁ K₂ : Set P} (hK₁c : IsClosed K₁) (hK₂c : IsClosed K₂) (hK₁b : Bornology.IsBounded K₁)
  (hK₂b : Bornology.IsBounded K₂) (hdisj : Disjoint K₁ K₂) (hconn : IsConnected (K₁ ∪ K₂)ᶜ)
  {F₁ F₂ : P → V} (hF₁o : F₁ ∈ R.Outgoing) (hF₂o : F₂ ∈ R.Outgoing) (hF₁s : F₁ ∈ R.SourceFree K₁ᶜ)
  (hF₂s : F₂ ∈ R.SourceFree K₂ᶜ) (pattern : A →ₗ[ℂ] (ι → ℝ) → H)
  (faithful : ∀ (a b : A), Set.EqOn (pattern a) (pattern b) {0}ᶜ → a = b)
  (hcard : 1 < Fintype.card ι) (hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ)
  (hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ)
  (hray : ∀ (a : A) (k : ι → ℝ), k ≠ 0 → pattern a (PhyslibQuantumOptics.direction k) = pattern a k)
  {U : Set (PhyslibQuantumOptics.Directions ι)} (hU : IsOpen U) (hne : U.Nonempty)
  {T : PhyslibQuantumOptics.Directions ι → Submodule ℂ H}
  (hFT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, pattern (R.farField F₁) ↑u ∈ T u)
  (hGT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, pattern (R.farField F₂) ↑u ∈ T u)
  {D : PhyslibQuantumOptics.Directions ι → H →ₗ[ℂ] W}
  (hD : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, ∀ v ∈ T u, (D u) v = 0 → v = 0)
  (h₁ : MeasureTheory.MemLp (fun u => (D u) (pattern (R.farField F₁) ↑u)) 2 ν)
  (h₂ : MeasureTheory.MemLp (fun u => (D u) (pattern (R.farField F₂) ↑u)) 2 ν) :
  ‖PhyslibQuantumOptics.overlap
        (MeasureTheory.MemLp.toLp (fun u => (D u) (pattern (R.farField F₁) ↑u)) h₁)
        (MeasureTheory.MemLp.toLp (fun u => (D u) (pattern (R.farField F₂) ↑u)) h₂)‖ <
    1
```

Hypotheses:

- `[ν.IsOpenPosMeasure]`
- `[ConnectedSpace P]`
- `hK₁c : IsClosed K₁`
- `hK₂c : IsClosed K₂`
- `hK₁b : Bornology.IsBounded K₁`
- `hK₂b : Bornology.IsBounded K₂`
- `hdisj : Disjoint K₁ K₂`
- `hconn : IsConnected (K₁ ∪ K₂)ᶜ`
- `hF₁o : F₁ ∈ R.Outgoing`
- `hF₂o : F₂ ∈ R.Outgoing`
- `hF₁s : F₁ ∈ R.SourceFree K₁ᶜ`
- `hF₂s : F₂ ∈ R.SourceFree K₂ᶜ`
- `faithful : ∀ (a b : A), Set.EqOn (pattern a) (pattern b) {0}ᶜ → a = b`
- `hcard : 1 < Fintype.card ι`
- `hF : AnalyticOnNhd ℝ (pattern (R.farField F₁)) {0}ᶜ`
- `hG : AnalyticOnNhd ℝ (pattern (R.farField F₂)) {0}ᶜ`
- `hray : ∀ (a : A) (k : ι → ℝ), k ≠ 0 → pattern a (PhyslibQuantumOptics.direction k) = pattern a k`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hFT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, pattern (R.farField F₁) ↑u ∈ T u`
- `hGT : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, pattern (R.farField F₂) ↑u ∈ T u`
- `hD : ∀ᵐ (u : PhyslibQuantumOptics.Directions ι) ∂ν.restrict U, ∀ v ∈ T u, (D u) v = 0 → v = 0`
- `h₁ : MeasureTheory.MemLp (fun u => (D u) (pattern (R.farField F₁) ↑u)) 2 ν`
- `h₂ : MeasureTheory.MemLp (fun u => (D u) (pattern (R.farField F₂) ↑u)) 2 ν`
