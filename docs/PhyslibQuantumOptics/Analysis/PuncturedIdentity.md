# Identity theorem on a punctured space

Module `PhyslibQuantumOptics.Analysis.PuncturedIdentity`, source [`PhyslibQuantumOptics/Analysis/PuncturedIdentity.lean`](../../../PhyslibQuantumOptics/Analysis/PuncturedIdentity.lean).

`E \ {0}` is connected when `dim E ≥ 2`, so two functions real-analytic there that agree (up to
a constant factor) on a nonempty open set agree on all of `E \ {0}`. When the agreement on the
open set holds only almost everywhere with respect to a measure positive on nonempty open sets
(`IsOpenPosMeasure`), continuity of analytic functions upgrades it to pointwise agreement first.

Typical use: far-field patterns extended homogeneously (degree 0) from the sphere to
`E \ {0}`. An aperture that keeps an open set of directions cannot tell "proportional on the
kept directions" from "proportional in every direction". Real-analyticity of such extensions,
for bounded sources, is `PhyslibQuantumOptics.analyticOnNhd_farFieldExt`.

### `PhyslibQuantumOptics.eqOn_punctured_of_eqOn_open`

**Identity theorem on `E \ {0}`, `dim E ≥ 2`.** If `f = c g` on a nonempty open subset of
`E \ {0}` and both are real-analytic on `E \ {0}`, then `f = c g` on all of `E \ {0}`.

```lean
theorem PhyslibQuantumOptics.eqOn_punctured_of_eqOn_open.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (hrank : 1 < Module.rank ℝ E) {f g : E → F} (hf : AnalyticOnNhd ℝ f {0}ᶜ)
  (hg : AnalyticOnNhd ℝ g {0}ᶜ) {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ)
  {c : ℂ} (hfg : Set.EqOn f (c • g) U) : Set.EqOn f (c • g) {0}ᶜ
```

Hypotheses:

- `hrank : 1 < Module.rank ℝ E`
- `hf : AnalyticOnNhd ℝ f {0}ᶜ`
- `hg : AnalyticOnNhd ℝ g {0}ᶜ`
- `hU : IsOpen U`
- `hUne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hfg : Set.EqOn f (c • g) U`

### `PhyslibQuantumOptics.eqOn_punctured_of_ae_eqOn_open`

**Almost-everywhere identity theorem on `E \ {0}`, `dim E ≥ 2`.** If `f = c • g` almost
everywhere on a nonempty open subset `U ⊆ E \ {0}` with respect to a measure positive on nonempty
open sets (`IsOpenPosMeasure`), and both `f` and `g` are real-analytic on `E \ {0}`, then
`f = c • g` pointwise on all of `E \ {0}`.

```lean
theorem PhyslibQuantumOptics.eqOn_punctured_of_ae_eqOn_open.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : MeasureTheory.Measure E}
  [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℂ F] (hrank : 1 < Module.rank ℝ E)
  {f g : E → F} (hf : AnalyticOnNhd ℝ f {0}ᶜ) (hg : AnalyticOnNhd ℝ g {0}ᶜ) {U : Set E}
  (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ} (hfg : f =ᵐ[μ.restrict U] c • g) :
  Set.EqOn f (c • g) {0}ᶜ
```

Hypotheses:

- `[μ.IsOpenPosMeasure]`
- `hrank : 1 < Module.rank ℝ E`
- `hf : AnalyticOnNhd ℝ f {0}ᶜ`
- `hg : AnalyticOnNhd ℝ g {0}ᶜ`
- `hU : IsOpen U`
- `hUne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `hfg : f =ᵐ[μ.restrict U] c • g`

### `PhyslibQuantumOptics.one_lt_rank_euclideanSpace_three`

Physical space `ℝ³` qualifies (`dim = 3 > 1`).

```lean
theorem PhyslibQuantumOptics.one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3))
```

### `PhyslibQuantumOptics.one_lt_rank_pi`

Coordinate space `ι → ℝ` qualifies whenever `card ι > 1`.

```lean
theorem PhyslibQuantumOptics.one_lt_rank_pi.{u_1} {ι : Type u_1} [Fintype ι] (h : 1 < Fintype.card ι) :
  1 < Module.rank ℝ (ι → ℝ)
```

Hypotheses:

- `h : 1 < Fintype.card ι`

### `PhyslibQuantumOptics.one_lt_rank_pi_fin_three`

Coordinate space `Fin 3 → ℝ` qualifies (`dim = 3 > 1`).

```lean
theorem PhyslibQuantumOptics.one_lt_rank_pi_fin_three : 1 < Module.rank ℝ (Fin 3 → ℝ)
```
