# Exact aperture proportionality for analytic exterior fields

Module `PhyslibQuantumOptics.Scattering.Aperture`, source [`PhyslibQuantumOptics/Scattering/Aperture.lean`](../../../PhyslibQuantumOptics/Scattering/Aperture.lean).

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

### `PhyslibQuantumOptics.exterior_components_proportional_of_common_mask`

A shared, nonvanishing mask on an open patch cannot make analytic exterior
components proportional unless they already share that proportionality globally.
Apply this to fixed Cartesian components of the transverse far field, not to components
in an arbitrary direction-dependent polarization basis.

```lean
theorem PhyslibQuantumOptics.exterior_components_proportional_of_common_mask.{u_1, u_2} {E : Type u_1}
  {I : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] (hrank : 1 < Module.rank ℝ E)
  {F G : I → E → ℂ} (hF : ∀ (i : I), AnalyticOnNhd ℝ (F i) {0}ᶜ)
  (hG : ∀ (i : I), AnalyticOnNhd ℝ (G i) {0}ᶜ) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
  (hU0 : U ⊆ {0}ᶜ) {w : I → E → ℂ} (hw : ∀ (i : I), ∀ x ∈ U, w i x ≠ 0) {c : ℂ}
  (h : ∀ (i : I), ∀ x ∈ U, w i x * F i x = c * (w i x * G i x)) (i : I) :
  Set.EqOn (F i) (c • G i) {0}ᶜ
```

Hypotheses:

- `hrank : 1 < Module.rank ℝ E`
- `hF : ∀ (i : I), AnalyticOnNhd ℝ (F i) {0}ᶜ`
- `hG : ∀ (i : I), AnalyticOnNhd ℝ (G i) {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hw : ∀ (i : I), ∀ x ∈ U, w i x ≠ 0`
- `h : ∀ (i : I), ∀ x ∈ U, w i x * F i x = c * (w i x * G i x)`

### `PhyslibQuantumOptics.exterior_components_proportional_of_common_mask_ae`

Almost-everywhere version of `exterior_components_proportional_of_common_mask` (e.g. from
Cauchy–Schwarz equality in `L²` with respect to an `IsOpenPosMeasure`).

```lean
theorem PhyslibQuantumOptics.exterior_components_proportional_of_common_mask_ae.{u_1, u_2} {E : Type u_1}
  {I : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsOpenPosMeasure] (hrank : 1 < Module.rank ℝ E) {F G : I → E → ℂ}
  (hF : ∀ (i : I), AnalyticOnNhd ℝ (F i) {0}ᶜ) (hG : ∀ (i : I), AnalyticOnNhd ℝ (G i) {0}ᶜ)
  {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {w : I → E → ℂ}
  (hw : ∀ (i : I), ∀ᵐ (x : E) ∂μ.restrict U, w i x ≠ 0) {c : ℂ}
  (h : ∀ (i : I), ∀ᵐ (x : E) ∂μ.restrict U, w i x * F i x = c * (w i x * G i x)) (i : I) :
  Set.EqOn (F i) (c • G i) {0}ᶜ
```

Hypotheses:

- `[μ.IsOpenPosMeasure]`
- `hrank : 1 < Module.rank ℝ E`
- `hF : ∀ (i : I), AnalyticOnNhd ℝ (F i) {0}ᶜ`
- `hG : ∀ (i : I), AnalyticOnNhd ℝ (G i) {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hw : ∀ (i : I), ∀ᵐ (x : E) ∂μ.restrict U, w i x ≠ 0`
- `h : ∀ (i : I), ∀ᵐ (x : E) ∂μ.restrict U, w i x * F i x = c * (w i x * G i x)`

### `PhyslibQuantumOptics.exterior_proportional_of_injective_analyser_on`

A common angularly varying complex-linear analyser which is injective on a
direction-dependent subspace `T x ≤ V` (for example the 2D transverse plane `x⊥ ⊂ ℂ³`) cannot
make analytic exterior fields lying in `T` proportional on an open patch unless they already
share that proportionality globally. It may mix polarization components and need not have
analytic entries.

```lean
theorem PhyslibQuantumOptics.exterior_proportional_of_injective_analyser_on.{u_1, u_2, u_3} {E : Type u_1}
  {V : Type u_2} {W : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W] (hrank : 1 < Module.rank ℝ E) {F G : E → V}
  (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ) {U : Set E} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {T : E → Submodule ℂ V} (hFT : ∀ x ∈ U, F x ∈ T x)
  (hGT : ∀ x ∈ U, G x ∈ T x) {M : E → V →ₗ[ℂ] W} (hM : ∀ x ∈ U, ∀ v ∈ T x, (M x) v = 0 → v = 0)
  {c : ℂ} (h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)) : Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `hrank : 1 < Module.rank ℝ E`
- `hF : AnalyticOnNhd ℝ F {0}ᶜ`
- `hG : AnalyticOnNhd ℝ G {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hFT : ∀ x ∈ U, F x ∈ T x`
- `hGT : ∀ x ∈ U, G x ∈ T x`
- `hM : ∀ x ∈ U, ∀ v ∈ T x, (M x) v = 0 → v = 0`
- `h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)`

### `PhyslibQuantumOptics.exterior_proportional_of_injective_analyser_on_ae`

Almost-everywhere version of `exterior_proportional_of_injective_analyser_on` for an
`IsOpenPosMeasure` `μ`.

```lean
theorem PhyslibQuantumOptics.exterior_proportional_of_injective_analyser_on_ae.{u_1, u_2, u_3}
  {E : Type u_1} {V : Type u_2} {W : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [μ.IsOpenPosMeasure] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [AddCommGroup W] [Module ℂ W] (hrank : 1 < Module.rank ℝ E) {F G : E → V}
  (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ) {U : Set E} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {T : E → Submodule ℂ V}
  (hFT : ∀ᵐ (x : E) ∂μ.restrict U, F x ∈ T x) (hGT : ∀ᵐ (x : E) ∂μ.restrict U, G x ∈ T x)
  {M : E → V →ₗ[ℂ] W} (hM : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (M x) v = 0 → v = 0) {c : ℂ}
  (h : ∀ᵐ (x : E) ∂μ.restrict U, (M x) (F x) = c • (M x) (G x)) : Set.EqOn F (c • G) {0}ᶜ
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
- `hM : ∀ᵐ (x : E) ∂μ.restrict U, ∀ v ∈ T x, (M x) v = 0 → v = 0`
- `h : ∀ᵐ (x : E) ∂μ.restrict U, (M x) (F x) = c • (M x) (G x)`

### `PhyslibQuantumOptics.exterior_proportional_of_injective_analyser`

The same conclusion for a common angularly varying complex-linear analyser
which is injective on the entire ambient space `V` on the open patch.
It may mix polarization components; it need not have analytic entries.

```lean
theorem PhyslibQuantumOptics.exterior_proportional_of_injective_analyser.{u_1, u_2, u_3} {E : Type u_1}
  {V : Type u_2} {W : Type u_3} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [AddCommMonoid W] [Module ℂ W] (hrank : 1 < Module.rank ℝ E) {F G : E → V}
  (hF : AnalyticOnNhd ℝ F {0}ᶜ) (hG : AnalyticOnNhd ℝ G {0}ᶜ) {U : Set E} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {M : E → V →ₗ[ℂ] W} (hM : ∀ x ∈ U, Function.Injective ⇑(M x))
  {c : ℂ} (h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)) : Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `hrank : 1 < Module.rank ℝ E`
- `hF : AnalyticOnNhd ℝ F {0}ᶜ`
- `hG : AnalyticOnNhd ℝ G {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hM : ∀ x ∈ U, Function.Injective ⇑(M x)`
- `h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)`

### `PhyslibQuantumOptics.transverseSubspace`

The complex transverse subspace `k⊥ = {v ∈ ℂ^ι | ∑ i, k_i v_i = 0}` at direction `k ∈ ℝ^ι`.

```lean
def PhyslibQuantumOptics.transverseSubspace.{u_1} {ι : Type u_1} [Fintype ι] (k : ι → ℝ) :
  Submodule ℂ (ι → ℂ)
```

Definition:

```lean
noncomputable def transverseSubspace {ι : Type*} [Fintype ι] (k : ι → ℝ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker
    ({ toFun := fun v => ∑ i, (k i : ℂ) * v i
       map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c v => by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun i _ => by ring } : (ι → ℂ) →ₗ[ℂ] ℂ)
```

### `PhyslibQuantumOptics.mem_transverseSubspace`

```lean
theorem PhyslibQuantumOptics.mem_transverseSubspace.{u_1} {ι : Type u_1} [Fintype ι] {k : ι → ℝ}
  {v : ι → ℂ} : v ∈ PhyslibQuantumOptics.transverseSubspace k ↔ ∑ i, ↑(k i) * v i = 0
```

### `PhyslibQuantumOptics.exterior_transverse_proportional_of_analyser`

**Transverse far-field analyser theorem.** A common analyser that is injective on the
transverse plane `k⊥` (e.g. a polarization-preserving optical system or 2-channel transverse
detector `ℂ³ → ℂ²`) cannot make distinct analytic transverse far fields proportional on an
open patch. Each Cartesian component `fun k => F k i` is assumed real-analytic (matching
`analyticOnNhd_exterior_fourier_mix`).

```lean
theorem PhyslibQuantumOptics.exterior_transverse_proportional_of_analyser.{u_1, u_2} {ι : Type u_1}
  {W : Type u_2} [Fintype ι] [AddCommGroup W] [Module ℂ W] (hcard : 1 < Fintype.card ι)
  {F G : (ι → ℝ) → ι → ℂ} (hF : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => F k i) {0}ᶜ)
  (hG : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => G k i) {0}ᶜ) {U : Set (ι → ℝ)} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
  (hFt : ∀ x ∈ U, F x ∈ PhyslibQuantumOptics.transverseSubspace x)
  (hGt : ∀ x ∈ U, G x ∈ PhyslibQuantumOptics.transverseSubspace x) {M : (ι → ℝ) → (ι → ℂ) →ₗ[ℂ] W}
  (hM : ∀ x ∈ U, ∀ v ∈ PhyslibQuantumOptics.transverseSubspace x, (M x) v = 0 → v = 0) {c : ℂ}
  (h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)) : Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `hcard : 1 < Fintype.card ι`
- `hF : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => F k i) {0}ᶜ`
- `hG : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => G k i) {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hFt : ∀ x ∈ U, F x ∈ PhyslibQuantumOptics.transverseSubspace x`
- `hGt : ∀ x ∈ U, G x ∈ PhyslibQuantumOptics.transverseSubspace x`
- `hM : ∀ x ∈ U, ∀ v ∈ PhyslibQuantumOptics.transverseSubspace x, (M x) v = 0 → v = 0`
- `h : ∀ x ∈ U, (M x) (F x) = c • (M x) (G x)`

### `PhyslibQuantumOptics.exterior_transverse_proportional_of_analyser_ae`

Almost-everywhere version of `exterior_transverse_proportional_of_analyser`.

```lean
theorem PhyslibQuantumOptics.exterior_transverse_proportional_of_analyser_ae.{u_1, u_2} {ι : Type u_1}
  {W : Type u_2} [Fintype ι] {μ : MeasureTheory.Measure (ι → ℝ)} [μ.IsOpenPosMeasure]
  [AddCommGroup W] [Module ℂ W] (hcard : 1 < Fintype.card ι) {F G : (ι → ℝ) → ι → ℂ}
  (hF : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => F k i) {0}ᶜ)
  (hG : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => G k i) {0}ᶜ) {U : Set (ι → ℝ)} (hU : IsOpen U)
  (hne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
  (hFt : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, F x ∈ PhyslibQuantumOptics.transverseSubspace x)
  (hGt : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, G x ∈ PhyslibQuantumOptics.transverseSubspace x)
  {M : (ι → ℝ) → (ι → ℂ) →ₗ[ℂ] W}
  (hM :
    ∀ᵐ (x : ι → ℝ) ∂μ.restrict U,
      ∀ v ∈ PhyslibQuantumOptics.transverseSubspace x, (M x) v = 0 → v = 0)
  {c : ℂ} (h : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, (M x) (F x) = c • (M x) (G x)) :
  Set.EqOn F (c • G) {0}ᶜ
```

Hypotheses:

- `[μ.IsOpenPosMeasure]`
- `hcard : 1 < Fintype.card ι`
- `hF : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => F k i) {0}ᶜ`
- `hG : ∀ (i : ι), AnalyticOnNhd ℝ (fun k => G k i) {0}ᶜ`
- `hU : IsOpen U`
- `hne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hFt : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, F x ∈ PhyslibQuantumOptics.transverseSubspace x`
- `hGt : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, G x ∈ PhyslibQuantumOptics.transverseSubspace x`
- `hM : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, ∀ v ∈ PhyslibQuantumOptics.transverseSubspace x, (M x) v = 0 → v = 0`
- `h : ∀ᵐ (x : ι → ℝ) ∂μ.restrict U, (M x) (F x) = c • (M x) (G x)`

### `PhyslibQuantumOptics.analyticOnNhd_complex_direction_component`

A Cartesian component of the outgoing unit direction, regarded as complex,
is real-analytic off the origin. Products and finite sums of these coordinates give
the angular coefficients in cross products and transverse projections.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_complex_direction_component.{u_1} {ι : Type u_1} [Fintype ι]
  (i : ι) : AnalyticOnNhd ℝ (fun k => ↑(PhyslibQuantumOptics.direction k i)) {0}ᶜ
```

### `PhyslibQuantumOptics.analyticOnNhd_exterior_fourier_mix`

Each fixed Cartesian component of an exterior field is analytic when represented
as a finite sum of angular analytic coefficients times bounded-source Fourier far fields.
This is a closure theorem for the representation, not a derivation of that representation
from the Maxwell transmission problem.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_exterior_fourier_mix.{u_1, u_2, u_3} {X : Type u_1}
  {J : Type u_2} {ι : Type u_3} [MeasurableSpace X] [Fintype J] [Fintype ι]
  {μ : MeasureTheory.Measure X} {f : J → X → ℂ} {φ : X → ι → ℝ}
  (hf : ∀ (j : J), MeasureTheory.Integrable (f j) μ) (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) (κ : ℝ) {a : J → (ι → ℝ) → ℂ}
  (ha : ∀ (j : J), AnalyticOnNhd ℝ (a j) {0}ᶜ) :
  AnalyticOnNhd ℝ (fun k => ∑ j, a j k * PhyslibQuantumOptics.farFieldExt μ (f j) φ κ k) {0}ᶜ
```

Hypotheses:

- `hf : ∀ (j : J), MeasureTheory.Integrable (f j) μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`
- `ha : ∀ (j : J), AnalyticOnNhd ℝ (a j) {0}ᶜ`
