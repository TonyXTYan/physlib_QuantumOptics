# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics and scattering: mode overlap, a
scattering framework, Fourier/Paley–Wiener analyticity of radiated fields, and unique continuation
for the Helmholtz equation. built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

## Contents

| Result | Lean | Status |
|---|---|---|
| `overlap` and `\|𝒪\| ≤ 1` | `overlap`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |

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
