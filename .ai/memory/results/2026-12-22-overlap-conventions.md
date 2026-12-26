# Two overlap conventions, one canonical

Date: 22 Dec 2026. Status: settled. Merged in [pull request 5](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/5) and [pull request 4](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/4).

- `overlap a b = ⟨a|b⟩/(‖a‖‖b‖)` is the canonical order, that of Mathlib's inner product.
- `overlapRev a b = ⟨b|a⟩/(‖a‖‖b‖)` is the reversed order. The two are complex conjugates with equal modulus (`overlapRev_apply`, `norm_overlapRev`).
- State new results with `overlap`.
