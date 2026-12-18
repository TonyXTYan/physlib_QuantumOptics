# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics: mode overlap, the Schmidt
decomposition, beam splitters with Zou–Wang–Mandel and Hong–Ou–Mandel interference, and optical
frequency combs with the f-2f measurement of the carrier-envelope offset. Work in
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
| Frequency combs (analytic field, `tone f t = e^{2πi f t}`): a pulse train with period `T` and carrier-envelope phase step `Δφ` is `E(t+T) = e^{iΔφ} E(t)`; a finite comb field `∑ aₙ e^{2πi (n f_rep + f_ceo) t}` is one, with `Δφ = 2π f_ceo / f_rep`; `e^{-2πi f_ceo t} E` is `T`-periodic; phase steps add under products and cancel in `\|E\|²`; only `f_ceo mod f_rep` is physical | `QuasiPeriodic`, `combLine`, `combField`, `cepSlip`, `combField_quasiPeriodic`, `QuasiPeriodic.mul_tone_periodic`, `QuasiPeriodic.mul`, `QuasiPeriodic.conj_mul`, `QuasiPeriodic.normSq`, `range_combLine_add_mul` | proved |
| Phase charge: a time-invariant map with `S[e^{iθ}h] = e^{iqθ} S[h]` turns phase step `Δφ` into `qΔφ` (offset `f_ceo` into `q f_ceo`); `q = 1` for linear optics and delays, `q = 2` for `E ↦ E²` (SHG), `q = 0` for `\|E\|²` (DFG); charges multiply under composition. SHG of a comb gives lines at `k f_rep + 2 f_ceo`; `(re E)² = (re E² + \|E\|²)/2` | `PhaseCovariant`, `PhaseCovariant.quasiPeriodic`, `.id`, `.delay`, `.sq`, `.normSq`, `.comp`, `combField_sq`, `normSq_combField`, `re_sq`, `combField_sub_time` | proved |
| f-2f: `2 fₙ − f₂ₙ = f_ceo`; with one pulse train feeding an arm of charge 1 (hypothesis: the supercontinuum keeps `f_rep`, `f_ceo`) and an arm of charge 2, the detector signal `\|A E + B E\|²` has self terms at multiples of `f_rep` and cross-term frequencies confined to `f_ceo mod f_rep` before taking the real part; explicit comb cross term at `(k − j) f_rep + f_ceo`; beat amplitude `\|∑ conj aₖ bₖ\| ≤ √(P₁P₂)`; a candidate lies in `[0, f_rep/2]`; `±f_ceo` give the same candidate frequency set, not necessarily the same populated spectrum. Two tones: `\|a e^{2πi f₁t} + b e^{2πi f₂t}\|² = \|a\|² + \|b\|² + 2\|a\|\|b\| cos(2π(f₂ − f₁)t + arg b − arg a)` | `two_mul_combLine_sub`, `f2f_beat`, `conj_combField_mul_combField`, `norm_beatAmplitude_le`, `exists_abs_combLine_le`, `range_abs_combLine_neg`, `normSq_two_tones`, `normSq_two_tones_cos` | proved |
| Comb lines from a pulse train (Fourier series): for continuous `E` with `E(t+T) = e^{iΔφ}E(t)`, `E(t) = ∑ₙ cₙ e^{2πi (n/T + f_ceo) t}`, `f_ceo = Δφ/(2πT)`, `cₙ = (1/T)∫₀ᵀ e^{-2πi fₙ t}E`; Parseval `∑\|cₙ\|² = (1/T)∫₀ᵀ\|E\|²` | `lineCoeff`, `offsetFreq`, `lineCoeff_eq_fourierCoeffOn`, `QuasiPeriodic.hasSum_lines`, `QuasiPeriodic.hasSum_lineCoeff_sq` | proved; hypotheses: `Summable cₙ` for the pointwise sum, `E ∈ L²(0,T]` for Parseval |
| Line amplitudes (Poisson summation): `∑ₘ e^{2πi f_ceo mT} g(t − mT) = ∑ₙ (1/T) ĝ(fₙ) e^{2πi fₙ t}`; the train has phase step `2π f_ceo T` | `pulseTrain`, `pulseTrain_quasiPeriodic`, `fourier_scaledEnvelope`, `pulseTrain_eq_tsum_lines` | proved; hypotheses: `g` continuous, `g = O(\|t\|^{-b})` with `b > 1`, `∑ₙ ĝ(fₙ)` summable |
| Finite trains: spectrum = array factor × `ĝ`; Dirichlet kernel `D_N` is `N` on the lines, zero at `f_rep/N` from a line, bounded between lines; `𝓕E_N/N → ĝ` on lines and `→ 0` off lines; symmetric trains converge to the infinite train | `trainOn`, `fourier_trainOn`, `dirichlet`, `dirichlet_mul`, `dirichlet_int`, `dirichlet_eq_zero`, `norm_dirichlet_le`, `norm_dirichlet_le_of_ne`, `tendsto_fourier_nPulseTrain_div_of_line`, `tendsto_fourier_nPulseTrain_div_of_not_line`, `tendsto_symmetricTrain` | proved; hypothesis: `g` integrable |
| Origin of `f_ceo`: a cavity steady state `A(t)e^{iω_c t}` reproduced after one round trip of length `L` (envelope at `v_g`, carrier at `v_p`) is quasi-periodic with `T = L/v_g` and `Δφ = ω_c L (1/v_g − 1/v_p)`, so `f_ceo = Δφ/(2πT) = f_c (1 − v_g/v_p) = f_c (1 − n/n_g)` | `propagate`, `roundTripSlip`, `quasiPeriodic_of_steadyState`, `roundTripSlip_div`, `roundTripSlip_div_index` | proved; hypothesis: the steady-state round-trip model (no dispersion model derived) |
| Absolute frequency: from `f_cw − fₙ = ±f_beat`, a wavemeter reading within `f_rep/2` of `f_cw` fixes the mode number, `n = round((w − f_ceo ∓ f_beat)/f_rep)`, and so `f_cw` | `modeNumber_unique`, `modeNumber_eq_round`, `absoluteFrequency_eq` | proved; hypotheses: sign of the beat known (`f_cw − fₙ = σ f_beat`), wavemeter error `< f_rep/2`, with exact comb and RF inputs |

### What an f-2f detector can see

The frequency lattice gives possible beat frequencies, not a guarantee of nonzero amplitude,
detector bandwidth, or signal-to-noise ratio. With `f_rep = 100 MHz`, `f_ceo = 25 MHz`, and
matched amplitudes `a = (1, 1)` and `b = (1, −1)`, the two contributions to
`C₀ = ∑ conj(aₖ) bₖ` cancel. The photocurrent has cross-term lines at 75 and 125 MHz but no
25 MHz line (`beatAmplitude_two_tooth_cancel`). In `Detection.lean`, `detectorRFCoeff_at_ceo`
and `detectorRFCoeff_at_ceo_ne_zero_iff` show that for `0 < f_ceo < f_rep/2`, the grouped CEO
coefficient of the ideal real square-law signal is nonzero exactly when `C₀` is nonzero. These are
finite-comb coefficient results, not a measured signal-to-noise guarantee. At DC or half the repetition rate, group all terms at the same
real frequency before interpreting the coefficient. A real readout must also pass the line and
resolve it above noise.

For absolute-frequency readout, the wavemeter margin assumes exact comb and signed RF beat inputs.
Repetition-rate error enters optical frequency with factor `n`, and CEO and beat errors also eat into
the half-spacing margin for rounding the mode index. With fixed beat sign and positive measured
repetition rate, a sufficient margin is
`|w − f_cw| + |δCEO| + |δbeat| + |n|·|δrep| < measured f_rep/2`.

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
