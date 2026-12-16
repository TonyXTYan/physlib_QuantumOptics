# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics: mode overlap, the Schmidt
decomposition, and beam splitters with Zou–Wang–Mandel and Hong–Ou–Mandel interference. Work in
progress on a scattering framework, Fourier/Paley–Wiener analyticity of radiated fields and unique
continuation for the Helmholtz equation lives on the branch `formalise/nogo-sup`, not on `main`.
Built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Contents

| Result | Lean | Status |
|---|---|---|
| Normalised overlap in both conventions: `overlap a b = ⟨a\|b⟩/(‖a‖‖b‖)` (canonical, Mathlib's inner product) and `overlapRev a b = ⟨b\|a⟩/(‖a‖‖b‖)`; they are complex conjugates with equal modulus; `\|𝒪\| ≤ 1` | `overlap`, `overlapRev`, `overlapRev_apply`, `overlap_comm`, `norm_overlapRev`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_overlapRev_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |
| Schmidt decomposition `M = U · diag(s) · W` of a pure bipartite state (coefficient matrix `M`) exists; in *any* such decomposition the number of nonzero `sₖ` is rank `M` (the Schmidt rank) | `SchmidtDecomposition`, `schmidt`, `SchmidtDecomposition.card_s_ne_zero` | proved |
| Effective Schmidt number (participation ratio) `K = 1 / Tr(ρ_A²) = 1 / ∑ sₖ⁴` (same from either reduced state), `1 ≤ K ≤ rank M ≤ min(d₁, d₂)`, `K = 1` iff separable. Not the integer Terhal–Horodecki Schmidt number | `effectiveSchmidtNumber`, `effectiveSchmidtNumber_eq`, `effectiveSchmidtNumber_eq_traceLeft`, `one_le_effectiveSchmidtNumber`, `effectiveSchmidtNumber_le_rank`, `effectiveSchmidtNumber_le_card_left/right`, `effectiveSchmidtNumber_eq_one_iff` | proved |
| Lossless beam splitter: 2×2 unitary on the port label, `T + R = 1`, 50:50 instance | `BeamSplitter`, `BeamSplitter.R_add_T`, `balanced` | proved |
| Zou–Wang–Mandel induced coherence (one pair, bucket detection): fringe `P(θ) = A + Re(e^{iθ} z)`, visibility `\|z\|/A`; 50:50, equal pump amplitudes ⟹ `V = \|⟪φ₀, φ₁⟫\| = \|𝒪\|`; with an object of transmission `τ`, `V = \|τ\| \|⟪χ, φ₁⟫\| ≤ \|⟪χ, φ₁⟫\|`; product pair states `φₖ = s ⊗ iₖ` ⟹ `V = \|⟪i₀, i₁⟫\|` | `detProb_eq`, `visibility_eq`, `visibility_balanced`, `visibility_balanced_overlap`, `visibility_balanced_transmission`, `visibility_balanced_transmission_le`, `visibility_balanced_product` | proved |
| Hong–Ou–Mandel (two photons, one per input port, general joint amplitude `Φ`, bucket coincidences): `P_c = (T² + R²)‖Φ‖² − 2RT Re⟪Φ, SΦ⟫`; 50:50 ⟹ `(1 − Re⟪Φ, SΦ⟫)/2`; product states ⟹ `(1 − \|⟪φ₀, φ₁⟫\|²)/2`, dip visibility `\|𝒪\|²` (general `T, R`: `2RT/(T² + R²) · \|𝒪\|²`); `⟪Φ, SΦ⟫` real; `P_c + P_00 + P_11 = ‖Φ‖²` | `coincProb_out`, `coincProb_out_balanced`, `coincProb_product_balanced`, `hom_visibility`, `hom_visibility_general`, `swapInner_im`, `coincProb_add_bunchProb_out` | proved |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library and fails unless it uses only `propext`, `Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

CI (`.github/workflows/build.yml`) builds and checks axioms on every push and pull request,
using the prebuilt Mathlib cache; superseded runs are cancelled.
