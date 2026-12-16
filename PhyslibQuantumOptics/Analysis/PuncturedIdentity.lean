/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Identity theorem on a punctured space

`E \ {0}` is connected when `dim E ≥ 2`, so two functions real-analytic there that agree (up to
a constant factor) on a nonempty open set agree on all of `E \ {0}`.

Typical use: far-field patterns extended homogeneously (degree 0) from the sphere to
`E \ {0}`. An aperture that keeps an open set of directions cannot tell "proportional on the
kept directions" from "proportional in every direction". Real-analyticity of such extensions,
for bounded sources, is `PhyslibQuantumOptics.analyticOnNhd_farFieldExt`.
-/

open Set Filter

namespace PhyslibQuantumOptics

/-- **Identity theorem on `E \ {0}`, `dim E ≥ 2`.** If `f = c g` on a nonempty open subset of
`E \ {0}` and both are real-analytic on `E \ {0}`, then `f = c g` on all of `E \ {0}`. -/
theorem eqOn_punctured_of_eqOn_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (hrank : 1 < Module.rank ℝ E)
    {f g : E → F} (hf : AnalyticOnNhd ℝ f {0}ᶜ) (hg : AnalyticOnNhd ℝ g {0}ᶜ)
    {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ}
    (hfg : EqOn f (c • g) U) : EqOn f (c • g) {0}ᶜ := by
  obtain ⟨z, hz⟩ := hUne
  exact hf.eqOn_of_preconnected_of_eventuallyEq (hg.const_smul (c := c))
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected (hU0 hz)
    (eventually_of_mem (hU.mem_nhds hz) hfg)

/-- Physical space `ℝ³` qualifies (`dim = 3 > 1`). -/
theorem one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

end PhyslibQuantumOptics
