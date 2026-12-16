# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics and scattering: mode overlap, the
Schmidt decomposition, beam splitters with Zou–Wang–Mandel and Hong–Ou–Mandel interference, a
scattering framework, Fourier/Paley–Wiener analyticity of radiated fields, and unique continuation
for the Helmholtz equation. built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Contents

| Result | Lean | Status |
|---|---|---|
| `overlap` and `\|𝒪\| ≤ 1` | `overlap`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |
| Schmidt decomposition `M = U · diag(s) · W` of a pure bipartite state (coefficient matrix `M`); number of nonzero `sₖ` = rank `M` | `SchmidtDecomposition`, `schmidt`, `card_schmidt_s_ne_zero` | proved |
| Schmidt number `K = 1 / Tr(ρ_A²) = 1 / ∑ sₖ⁴` (same from either reduced state), `1 ≤ K ≤ min(d₁, d₂)`, `K = 1` iff separable | `schmidtNumber`, `schmidtNumber_eq`, `schmidtNumber_eq_traceLeft`, `one_le_schmidtNumber`, `schmidtNumber_le_card_left/right`, `schmidtNumber_eq_one_iff` | proved |
| Lossless beam splitter: 2×2 unitary on the port label, `T + R = 1`, 50:50 instance | `BeamSplitter`, `BeamSplitter.R_add_T`, `balanced` | proved |
| Zou–Wang–Mandel induced coherence (one pair, bucket detection): fringe `P(θ) = A + Re(e^{iθ} z)`, visibility `\|z\|/A`; 50:50, equal pump amplitudes ⟹ `V = \|⟪φ₀, φ₁⟫\| = \|𝒪\|`; with an object of transmission `τ`, `V = \|τ\| \|⟪χ, φ₁⟫\|` | `detProb_eq`, `visibility_eq`, `visibility_balanced`, `visibility_balanced_overlap`, `visibility_balanced_transmission` | proved |
| Hong–Ou–Mandel (two photons, one per input port, general joint amplitude `Φ`, bucket coincidences): `P_c = (T² + R²)‖Φ‖² − 2RT Re⟪Φ, SΦ⟫`; 50:50 ⟹ `(1 − Re⟪Φ, SΦ⟫)/2`; product states ⟹ `(1 − \|⟪φ₀, φ₁⟫\|²)/2`, dip visibility `\|𝒪\|²` | `coincProb_out`, `coincProb_out_balanced`, `coincProb_product_balanced`, `hom_visibility` | proved |

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` prints the axioms of every main
result (only `propext`, `Classical.choice`, `Quot.sound` should appear).

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

CI (`.github/workflows/build.yml`) builds and checks axioms on every push and pull request,
using the prebuilt Mathlib cache; superseded runs are cancelled.
