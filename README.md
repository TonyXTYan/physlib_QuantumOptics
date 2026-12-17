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
| `overlap` and `\|𝒪\| ≤ 1` | `overlap`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |
| 1D Paley–Wiener: ∫₋ᴿᴿ f(z)e^{iωz}dz is entire, so real-analytic in ω | `differentiable_fourierCompact`, `analyticAt_fourierCompact` | proved |
| Identity theorem for such transforms (equal on an open band ⇒ equal) | `eq_of_eqOn_interval` | proved |
| Several-variable Paley–Wiener: ∫ f e^{i z·φ} dμ (φ bounded μ-a.e.) is entire on ℂⁿ, its restriction to ℝⁿ real-analytic; in particular for f integrable on a bounded set with φ = id | `analyticOnNhd_fourierLaplace`, `analyticOnNhd_fourierBounded`, `analyticOnNhd_fourierBounded_restrict` | proved (Osgood's lemma from TauCeti) |
| Far field of a bounded source, extended homogeneously, is real-analytic on ℝⁿ∖{0} | `analyticOnNhd_farFieldExt`, `analyticOnNhd_farFieldExt_euclidean` | proved |
| Identity theorem on E∖{0}, dim E ≥ 2 (aperture keeping an open cone of directions), for two independent sources | `eqOn_punctured_of_eqOn_open`, `farFieldExt_eqOn_of_eqOn_open` | proved |
| Free-space Helmholtz Δu + κ²u = 0: solutions are real-analytic | `analyticOnNhd_of_helmholtz` | proved (harmonic ⇒ analytic from TauCeti) |
| Unique continuation for free-space Helmholtz on a connected open set | `eqOn_zero_of_helmholtz` | proved |
| Shared angular mask on an open patch: retaining all components cannot create exact proportionality between different analytic exterior patterns | `exterior_components_proportional_of_common_mask` | exterior result; see [scope](APERTURE-SCOPE.md) |
| Common angular polarisation mixing: the same identity holds if the analyser is injective on the represented field space | `exterior_proportional_of_injective_analyser` | exterior result |
| Exterior patterns expressed as finite analytic combinations of bounded-source Fourier far fields are analytic | `analyticOnNhd_exterior_fourier_mix` | given the exterior representation |
| Abstract fixed-frequency radiation problem (locality, radiation condition, energy balance, Rellich + unique continuation as explicit hypotheses) | `RadiationModel`, `RadiationModel.trivialModel` (hypotheses jointly satisfiable) | framework |
| Uniqueness: a source-free outgoing field in a connected space vanishes | `RadiationModel.uniqueness` | proved from the model's hypotheses |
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
