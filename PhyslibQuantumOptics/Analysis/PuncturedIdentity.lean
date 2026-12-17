/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Identity theorem on a punctured space

`E \ {0}` is connected when `dim E ≥ 2`, so two functions real-analytic there that agree (up to
a constant factor) on a nonempty open set agree on all of `E \ {0}`. When the agreement on the
open set holds only almost everywhere with respect to a measure positive on nonempty open sets
(`IsOpenPosMeasure`), continuity of analytic functions upgrades it to pointwise agreement first.

Typical use: far-field patterns extended homogeneously (degree 0) from the sphere to
`E \ {0}`. An aperture that keeps an open set of directions cannot tell "proportional on the
kept directions" from "proportional in every direction". Real-analyticity of such extensions,
for bounded sources, is `PhyslibQuantumOptics.analyticOnNhd_farFieldExt`.
-/

open Set Filter MeasureTheory

namespace PhyslibQuantumOptics

/-- **Identity theorem on `E \ {0}`, `dim E ≥ 2`.** If `f = c g` on a nonempty open subset of
`E \ {0}` and both are real-analytic on `E \ {0}`, then `f = c g` on all of `E \ {0}`. -/
theorem eqOn_punctured_of_eqOn_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (hrank : 1 < Module.rank ℝ E)
    {f g : E → F} (hf : AnalyticOnNhd ℝ f {0}ᶜ) (hg : AnalyticOnNhd ℝ g {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ}
    (hfg : EqOn f (c • g) U) : EqOn f (c • g) {0}ᶜ := by
  obtain ⟨z, hz⟩ := hUne
  exact hf.eqOn_of_preconnected_of_eventuallyEq (hg.const_smul (c := c))
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected (hU0 hz)
    (eventually_of_mem (hU.mem_nhds hz) hfg)

/-- **Almost-everywhere identity theorem on `E \ {0}`, `dim E ≥ 2`.** If `f = c • g` almost
everywhere on a nonempty open subset `U ⊆ E \ {0}` with respect to a measure positive on nonempty
open sets (`IsOpenPosMeasure`), and both `f` and `g` are real-analytic on `E \ {0}`, then
`f = c • g` pointwise on all of `E \ {0}`. -/
theorem eqOn_punctured_of_ae_eqOn_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : MeasureTheory.Measure E} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (hrank : 1 < Module.rank ℝ E)
    {f g : E → F} (hf : AnalyticOnNhd ℝ f {0}ᶜ) (hg : AnalyticOnNhd ℝ g {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ}
    (hfg : f =ᵐ[μ.restrict U] c • g) : EqOn f (c • g) {0}ᶜ :=
  eqOn_punctured_of_eqOn_open hrank hf hg hU hUne hU0
    (Measure.eqOn_open_of_ae_eq hfg hU (hf.continuousOn.mono hU0)
      ((hg.const_smul (c := c)).continuousOn.mono hU0))

/-- Physical space `ℝ³` qualifies (`dim = 3 > 1`). -/
theorem one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- Coordinate space `ι → ℝ` qualifies whenever `card ι > 1`. -/
theorem one_lt_rank_pi {ι : Type*} [Fintype ι] (h : 1 < Fintype.card ι) :
    1 < Module.rank ℝ (ι → ℝ) := by
  apply Module.one_lt_rank_of_one_lt_finrank
  have hfr : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
  rwa [hfr]

/-- Coordinate space `Fin 3 → ℝ` qualifies (`dim = 3 > 1`). -/
theorem one_lt_rank_pi_fin_three : 1 < Module.rank ℝ (Fin 3 → ℝ) :=
  one_lt_rank_pi (by simp only [Fintype.card_fin]; norm_num)

end PhyslibQuantumOptics
