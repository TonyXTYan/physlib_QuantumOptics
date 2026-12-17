# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics and scattering: mode overlap, a
scattering framework, Fourier/Paley–Wiener analyticity of radiated fields, and unique continuation
for the Helmholtz equation. built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

Further dependency (Lake `require`, pinned by commit; fork of the upstream project, credited
there):

* [TonyXTYan/TauCeti](https://github.com/TonyXTYan/TauCeti) (fork of TauCetiProject/TauCeti) at
  `aa3cfad1`, the last upstream commit on Lean `v4.36.0` / Mathlib `fc4f59e5` (same Mathlib as
  above), for Osgood's lemma (holomorphic ⇒ analytic in several variables) and
  harmonic ⇒ real-analytic. Its modules build unchanged here.

## Contents

| Result | Lean | Status |
|---|---|---|
| Normalised overlap in both conventions (`overlap` follows Mathlib, `overlapRev` reversed) and `\|𝒪\| ≤ 1` | `overlap`, `overlapRev`, `overlap_comm`, `norm_overlapRev`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_overlapRev_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |
| 1D Paley–Wiener: ∫₋ᴿᴿ f(z)e^{iωz}dz is entire, so real-analytic in ω | `differentiable_fourierCompact`, `analyticAt_fourierCompact` | proved |
| Identity theorem for such transforms (equal on an open band ⇒ equal) | `eq_of_eqOn_interval` | proved |
| Several-variable Paley–Wiener: ∫ f e^{i z·φ} dμ (φ bounded μ-a.e.) is entire on ℂⁿ, its restriction to ℝⁿ real-analytic; in particular for f integrable on a bounded set with φ = id | `analyticOnNhd_fourierLaplace`, `analyticOnNhd_fourierBounded`, `analyticOnNhd_fourierBounded_restrict` | proved (Osgood's lemma from TauCeti) |
| Far field of a bounded source, extended homogeneously, is degree-0 homogeneous and real-analytic on ℝⁿ∖{0} | `farFieldExt_smul_pos`, `analyticOnNhd_farFieldExt`, `analyticOnNhd_farFieldExt_euclidean` | proved |
| Identity theorem on E∖{0}, dim E ≥ 2 (pointwise, `IsOpenPosMeasure` a.e., or lifted from an open patch on the unit sphere), for two independent sources | `eqOn_punctured_of_eqOn_open`, `eqOn_punctured_of_ae_eqOn_open`, `farFieldExt_eqOn_of_eqOn_open`, `farFieldExt_eqOn_of_eqOn_sphere_open`, `one_lt_rank_pi`, `one_lt_rank_pi_fin_three` | proved |
| Free-space Helmholtz Δu + κ²u = 0: solutions are real-analytic | `analyticOnNhd_of_helmholtz` | proved (harmonic ⇒ analytic from TauCeti) |
| Unique continuation for free-space Helmholtz on a connected open set | `eqOn_zero_of_helmholtz` | proved |
| Shared angular mask on an open patch (pointwise or a.e.): retaining all components cannot create exact proportionality between different analytic exterior patterns | `exterior_components_proportional_of_common_mask`, `exterior_components_proportional_of_common_mask_ae` | exterior result; see [scope](APERTURE-SCOPE.md) |
| Common angular polarisation mixing: the same identity holds if the analyser is injective on a direction-dependent subspace (in particular the 2D transverse plane `k⊥ ⊂ ℂ³`, pointwise or a.e.) | `exterior_proportional_of_injective_analyser`, `exterior_proportional_of_injective_analyser_on`, `exterior_proportional_of_injective_analyser_on_ae`, `transverseSubspace`, `exterior_transverse_proportional_of_analyser`, `exterior_transverse_proportional_of_analyser_ae` | exterior result |
| Exterior patterns expressed as finite analytic combinations of bounded-source Fourier far fields are analytic | `analyticOnNhd_exterior_fourier_mix` | given the exterior representation |
| Abstract fixed-frequency radiation problem (locality, radiation condition, energy balance, Rellich + unique continuation as explicit hypotheses) | `RadiationModel`, `RadiationModel.trivialModel` (hypotheses jointly satisfiable) | framework |
| Uniqueness and disjoint-support cut-and-glue no-go (`farField F₁ ≠ c • farField F₂` and `\|𝒪\| < 1` for radiating disjoint sources) | `RadiationModel.uniqueness`, `RadiationModel.eqOn_zero_of_proportional_disjoint`, `RadiationModel.farField_ne_smul_of_disjoint`, `RadiationModel.norm_overlap_farField_lt_one_of_disjoint` | proved from the model's hypotheses |
| Energy balance + passivity ⇒ zero far field | `farField_eq_zero_of_energy` | proved |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library, including what it uses from TauCeti, and fails unless it uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

CI (`.github/workflows/build.yml`) builds and checks axioms on every push and pull request,
using the prebuilt Mathlib cache; superseded runs are cancelled.
