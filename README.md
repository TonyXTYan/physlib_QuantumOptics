# physlib_QuantumOptics

Lean 4 formalisations of general results in quantum optics: mode overlap, the Schmidt
decomposition, beam splitters with Zou–Wang–Mandel and Hong–Ou–Mandel interference (including
lossy and dispersive splitters, detector efficiency, mixed inputs and multi-pair emission), the
two-mode squeezed vacuum and the Bell correlations of a multi-pair source, optical
frequency combs with the f-2f measurement of the carrier-envelope offset, and scattering: an abstract
radiation problem, Fourier/Paley–Wiener analyticity of radiated fields, exterior aperture and
analyser identities, and unique continuation for the free-space Helmholtz equation.
Built on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib) (fork of
leanprover-community/physlib), pinned to commit `9e41c32` (Lean `v4.36.0`, Mathlib `v4.36.0`).

**Read the proofs:** [documentation website](https://tonyxtyan.github.io/physlib_QuantumOptics/), with every
statement and its hypotheses. AI agents: start at [docs/README.md](docs/README.md), the same reference as
plain text.

Further dependencies are pinned by commit through Lake.

* [TonyXTYan/TauCeti](https://github.com/TonyXTYan/TauCeti) (fork of TauCetiProject/TauCeti) at
  `aa3cfad1`, the last upstream commit on Lean `v4.36.0` / Mathlib `fc4f59e5` (same Mathlib as
  above), for Osgood's lemma (holomorphic ⇒ analytic in several variables) and
  harmonic ⇒ real-analytic. Its modules build unchanged here.
* [SheenaAsuka/Lean4EM](https://github.com/SheenaAsuka/Lean4EM/tree/ea1eae85a532908b0585b1697b163cabf729b8c1)
  at `ea1eae85` supplies the source-free phasor equations, their vector Helmholtz equations and
  plane waves. Its Lean and Mathlib pins are `v4.33.0`. The modules build unchanged with our
  direct `v4.36.0` pin. Copies or substantial portions of Lean4EM must retain Sheena Asuka’s
  [MIT notice](https://github.com/SheenaAsuka/Lean4EM/blob/ea1eae85a532908b0585b1697b163cabf729b8c1/LICENSE).

## Contents

| Result | Lean | Status |
|---|---|---|
| Normalised overlap in both conventions: `overlap a b = ⟨a\|b⟩/(‖a‖‖b‖)` (canonical, Mathlib's inner product) and `overlapRev a b = ⟨b\|a⟩/(‖a‖‖b‖)`; they are complex conjugates with equal modulus; `\|𝒪\| ≤ 1` | `overlap`, `overlapRev`, `overlapRev_apply`, `overlap_comm`, `norm_overlapRev`, `norm_overlap_le_one` | proved |
| \|𝒪\| = 1 iff the amplitudes are proportional (Cauchy–Schwarz equality) | `norm_overlap_eq_one_iff`, `norm_overlapRev_eq_one_iff`, `norm_inner_eq_one_iff_eq_phase_smul` | proved |
| Schmidt decomposition `M = U · diag(s) · W` of a pure bipartite state (coefficient matrix `M`) exists; in *any* such decomposition the number of nonzero `sₖ` is rank `M` (the Schmidt rank) | `SchmidtDecomposition`, `schmidt`, `SchmidtDecomposition.card_s_ne_zero` | proved |
| Effective Schmidt number (participation ratio) `K = 1 / Tr(ρ_A²) = 1 / ∑ sₖ⁴` (same from either reduced state), `1 ≤ K ≤ rank M ≤ min(d₁, d₂)`, `K = 1` iff separable. Not the integer Terhal–Horodecki Schmidt number | `effectiveSchmidtNumber`, `effectiveSchmidtNumber_eq`, `effectiveSchmidtNumber_eq_traceLeft`, `one_le_effectiveSchmidtNumber`, `effectiveSchmidtNumber_le_rank`, `effectiveSchmidtNumber_le_card_left/right`, `effectiveSchmidtNumber_eq_one_iff` | proved |
| Lossless beam splitter: 2×2 unitary on the port label, `T + R = 1`, 50:50 instance | `BeamSplitter`, `BeamSplitter.R_add_T`, `balanced` | proved |
| Zou–Wang–Mandel induced coherence (one pair, bucket detection): fringe `P(θ) = A + Re(e^{iθ} z)`, visibility `\|z\|/A`; 50:50, equal pump amplitudes ⟹ `V = \|⟪φ₀, φ₁⟫\| = \|𝒪\|`; with an object of transmission `τ` in the idler (`φ₀ = τχ + l`, the lost part `l` orthogonal to `χ` and `φ₁`), `V = \|τ\| \|⟪χ, φ₁⟫\| ≤ \|⟪χ, φ₁⟫\|`; product pair states `φₖ = s ⊗ iₖ` ⟹ `V = \|⟪i₀, i₁⟫\|` | `detProb_eq`, `visibility_eq`, `visibility_balanced`, `visibility_balanced_overlap`, `visibility_balanced_transmission`, `visibility_balanced_transmission_le`, `visibility_balanced_product` | proved |
| Hong–Ou–Mandel (two photons, one per input port, general joint amplitude `Φ`, bucket coincidences): `P_c = (T² + R²)‖Φ‖² − 2RT Re⟪Φ, SΦ⟫`; 50:50 ⟹ `(1 − Re⟪Φ, SΦ⟫)/2`; product states ⟹ `(1 − \|⟪φ₀, φ₁⟫\|²)/2`, dip visibility `\|𝒪\|²` (general `T, R`: `2RT/(T² + R²) · \|𝒪\|²`); `⟪Φ, SΦ⟫` real; `P_c + P_00 + P_11 = ‖Φ‖²` | `coincProb_out`, `coincProb_out_balanced`, `coincProb_product_balanced`, `hom_visibility`, `hom_visibility_general`, `swapInner_im`, `coincProb_add_bunchProb_out` | proved |
| General linear two-port (mode-dependent `2×2` matrices `M x`, lossy and/or dispersive): `P_c = ∑_{x,y} \|a Φ x y + b Φ y x\|²` with both-transmitted `a = M_x00 M_y11` and both-reflected `b = M_x01 M_y10`; bounds `∑(\|a\|\|Φxy\| ∓ \|b\|\|Φyx\|)²`; constant `M`: `(\|a\|² + \|b\|²)‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`; `\|⟪Φ, SΦ⟫\| ≤ ‖Φ‖²` | `twoPhotonOutGen`, `twoPhotonOutGen_const`, `coincProb_outGen`, `coincProb_outGen_expand`, `coincProb_outGen_ge`, `coincProb_outGen_le`, `coincProb_outGen_const`, `norm_swapInner_le` | proved |
| Lossy beam splitter (contraction `M`): two-photon survival probability never increases; HOM `P_c = (\|a\|² + \|b\|²)‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`; visibility `-2 Re(conj a b)/(\|a\|² + \|b\|²) · \|⟪φ₀, φ₁⟫\|²` with `\|V\| ≤ \|⟪φ₀, φ₁⟫\|²`; lossless ⟹ `Re(conj a b) = -RT` (dip only); `[[t, r], [r, t]]` is lossy-physical iff `\|t ± r\| ≤ 1` (Barnett); identical photons `P_c = \|t² + r²\|²‖Φ‖²`; `t = r = 1/2` gives a HOM peak (identical `1/4` vs orthogonal `1/8`) | `IsContraction`, `LossyBeamSplitter`, `BeamSplitter.toLossy`, `totalProb_twoPhotonOutGen_le`, `lossProb_nonneg`, `coincProb_lossy`, `coincProb_lossy_product`, `hom_visibility_lossy`, `abs_hom_visibility_lossy_le`, `BeamSplitter.re_conj_trans_refl`, `isContraction_symmetric_iff`, `coincProb_symmetric_identical`, `hom_peak` | proved |
| Dispersive lossless beam splitter (`B x` per internal mode): `P_c = ∑ (T_x T_y \|Φxy\|² + R_x R_y \|Φyx\|²) - 2 Re⟪Φ̃, SΦ̃⟫`, `Φ̃ x y = conj(u_x) Φ x y`, `u_x = conj(B_x00) B_x01`; indistinguishable photons through a lossless splitter `P_c = (T - R)²‖Φ‖²`; with a mode-independent `T`, dispersion gives `P_c ≥ (T - R)²‖Φ‖²` (only fills the dip); input-port phases = re-phased biphoton, output-port phases drop out | `dispMatrix`, `BeamSplitter.crossAmp`, `coincProb_dispersive`, `coincProb_dispersive_nondispersive`, `coincProb_out_symmetric`, `coincProb_dispersive_ge`, `twoPhotonOutGen_inputPhases`, `coincProb_outputPhases` | proved |
| Detector efficiency and filtering: per-photon `√η` loss model (branches add to one); port efficiencies `η₀, η₁` scale HOM coincidences by `η₀η₁` and leave the visibility unchanged; a port-independent spectral filter commutes with the splitter, and the filtered HOM visibility is `2RT/(T² + R²) · \|𝒪(√η φ₀, √η φ₁)\|²`; ZWM: a filter `F` moves onto the pair states, 50:50 `V = 2\|⟪Fφ₀, Fφ₁⟫\|/(‖Fφ₀‖² + ‖Fφ₁‖²)` (`visibility_balanced_general` for any norms); uniform efficiency leaves `V` unchanged | `detFilter`, `normSq_detFilter`, `detected_add_undetected`, `coincProb_detFilter_le`, `coincProb_detFilter_port`, `coincProb_hom_efficiency`, `hom_visibility_efficiency`, `detFilter_twoPhotonOutGen`, `detFilter_inputState`, `coincProb_hom_filtered`, `hom_visibility_filtered`, `detProb_filtered`, `visibility_balanced_general`, `visibility_balanced_filtered`, `visibility_efficiency` | proved |
| Mixed inputs: ensemble-averaged HOM depends only on the density matrix `ρ`, `P_c = (T² + R²) Re Tr ρ - 2RT Re Tr(ρS)`; independent photons `Tr((ρ₀⊗ρ₁)S) = Tr(ρ₀ρ₁)`, 50:50 visibility `Re Tr(ρ₀ρ₁)`, identical photons: purity; two heralded photons from independent identical sources: `V = 1/K` (effective Schmidt number); ZWM ensemble: `V = \|∑ w_k z_k\| / ∑ w_k A_k`, 50:50 `V = \|∑ w_k ⟪φ₀ₖ, φ₁ₖ⟫\| ≤ ∑ w_k \|⟪φ₀ₖ, φ₁ₖ⟫\|` | `ensembleDensity`, `swapTrace`, `mixedCoincProb`, `ensemble_coincProb`, `ensemble_coincProb_eq`, `swapTrace_kronecker`, `mixedCoincProb_product`, `hom_visibility_mixed`, `hom_visibility_identical`, `hom_visibility_heralded`, `fringeVisibility_offset_add_re`, `detProb_ensemble`, `visibility_ensemble`, `visibility_ensemble_balanced`, `visibility_ensemble_le` | proved; model: heralded state = partial trace over the idler (ideal bucket herald) |
| Multi-pair emission: thermal pair number `(1 - q)qⁿ`: normalised, mean `q/(1 - q)`, `g⁽²⁾ = 2`, `P(n ≥ 2)/P(n ≥ 1) = q`; ideal herald: heralded `g⁽²⁾_h = 2q`; herald efficiency `η`: click probability `ηq/(1 - (1 - η)q)`, multi-pair fraction given a click `q(2 - η - (1 - η)q) ≥ q`; independent thermal modes: `E[N(N - 1)] = (∑μ)² + ∑μ²`, `g⁽²⁾ = 1 + ∑μ²/(∑μ)²`; with `μ_k ∝ s_k²`, `g⁽²⁾ = 1 + 1/K` | `pairProb`, `hasSum_pairProb`, `hasSum_mean_pairProb`, `hasSum_factorial_pairProb`, `g2_thermal`, `multiPairFraction`, `g2_heralded`, `thresholdClick`, `heraldProb_eq`, `multiPairFraction_eff`, `multiPairFraction_eff_ge`, `factorialMoment_sum_indep`, `g2_sum_indep`, `g2_schmidt` | proved; hypotheses: click model `1 - (1 - η)ⁿ`, and, for the many-mode rows, modes pairwise independent and thermal with `E[n_k] = c s_k²`; the next two rows derive the thermal distribution and the independence for a product of two-mode squeezers, where `E[n_k] ∝ s_k²` holds at low gain only |
| Two-mode squeezed vacuum from the Hamiltonian `H = iħκ(u a†b† − ū ab)` in the number basis `ℓ²(ℕ × ℕ)`: `(1/cosh r)∑(u tanh r)ⁿ\|n, n⟩`, `r = κt`, solves the Schrödinger equation from the vacuum and is the **only** solution (`H` unbounded); Born rule `P(m, n) = δₘₙ pairProb (tanh² r) n`; so each arm is thermal with mean `sinh² r`, `g⁽²⁾ = 2`, `⟨n_a n_b⟩/(⟨n_a⟩⟨n_b⟩) = 2 + 1/sinh² r` | `tmsv`, `tmsv_isSqueezeSolution`, `IsSqueezeSolution.unique`, `eq_tmsv_of_isSqueezeSolution`, `pairStatistics_of_squeezing`, `hasSum_tmsv_iff`, `hasSum_marginal_tmsv`, `mean_tmsv`, `g2_tmsv`, `heraldProb_tmsv`, `crossCorrelation_tmsv` | proved; hypotheses: undepleted pump, one pair of modes, vacuum start |
| Many independently squeezed mode pairs `⨂ₖ\|tmsv rₖ⟩`: joint distribution = Born rule of the product state; independence, `L²`, thermal moments and `E[n_k] = sinh² r_k` proved, so `g⁽²⁾ = 1 + ∑sinh⁴ rₖ/(∑sinh² rₖ)²` at any gain, `→ 1 + 1/K` at low gain when `rₖ ∝ sₖ` | `squeezedNumbers`, `squeezedNumbers_singleton`, `memLp_number`, `integral_number`, `thermal_number`, `indepFun_number`, `g2_squeezed`, `tendsto_g2_lowGain`, `tendsto_g2_schmidt` | proved; hypothesis: the source is a product of two-mode squeezers with gains `x sₖ` (Bloch–Messiah not proved) |
| Bell correlations of a multi-pair source: two squeezed vacua `(a₀, b₀)`, `(a₁, b₁)`, any splitter on each side, coincidences counted as `⟨n_{a,i} n_{b,j}⟩` and normalised by their sum: `E = (1 + μ)/(1 + 3μ) · E₁`, `μ = sinh² r` per mode, `E₁` the single-pair correlation; Bragg splitters: `E = −(1 + μ)/(1 + 3μ) cos(φ_A + φ_B − α)`, `S = 2√2(1 + μ)/(1 + 3μ)` at the standard CHSH phases; there `S > 2` iff `μ < (2√2 − 1)/7`, iff `tanh² r < (√2 − 1)/2`, iff `g > 3 + 2√2` for the cross-correlation `g = 2 + 1/μ`; equal efficiencies on a side drop out | `coincRate`, `coincRate_eq`, `coincRate_equal_gain`, `bellCorr_eq`, `bragg`, `bellCorr_bragg`, `visibility_eq_tanh`, `visibility_eq_crossCorrelation`, `chsh_bragg`, `chsh_gt_two_iff`, `chsh_gt_two_iff_tanh`, `chsh_gt_two_iff_crossCorrelation`, `bellCorr_efficiency` | proved; hypotheses: equal gains, number-resolving detectors, no other modes; reading `S > 2` as a Bell violation needs fair sampling |
| Frequency combs (analytic field, `tone f t = e^{2πi f t}`): a pulse train with period `T` and carrier-envelope phase step `Δφ` is `E(t+T) = e^{iΔφ} E(t)`; a finite comb field `∑ aₙ e^{2πi (n f_rep + f_ceo) t}` is one, with `Δφ = 2π f_ceo / f_rep`; `e^{-2πi f_ceo t} E` is `T`-periodic; phase steps add under products and cancel in `\|E\|²`; only `f_ceo mod f_rep` is physical | `QuasiPeriodic`, `combLine`, `combField`, `cepSlip`, `combField_quasiPeriodic`, `QuasiPeriodic.mul_tone_periodic`, `QuasiPeriodic.mul`, `QuasiPeriodic.conj_mul`, `QuasiPeriodic.normSq`, `range_combLine_add_mul` | proved |
| Phase charge: a time-invariant map with `S[e^{iθ}h] = e^{iqθ} S[h]` turns phase step `Δφ` into `qΔφ` (offset `f_ceo` into `q f_ceo`); `q = 1` for linear optics and delays, `q = 2` for `E ↦ E²` (SHG), `q = 0` for `\|E\|²` (DFG); charges multiply under composition. SHG of a comb gives lines at `k f_rep + 2 f_ceo`; `(re E)² = (re E² + \|E\|²)/2` | `PhaseCovariant`, `PhaseCovariant.quasiPeriodic`, `.id`, `.delay`, `.sq`, `.normSq`, `.comp`, `combField_sq`, `normSq_combField`, `re_sq`, `combField_sub_time` | proved |
| f-2f: `2 fₙ − f₂ₙ = f_ceo`; with one pulse train feeding an arm of charge 1 (hypothesis: the supercontinuum keeps `f_rep`, `f_ceo`) and an arm of charge 2, the detector signal `\|A E + B E\|²` has self terms at multiples of `f_rep` and a cross term at `f_ceo mod f_rep`; explicit comb cross term at `(k − j) f_rep + f_ceo`; beat amplitude `\|∑ conj aₖ bₖ\| ≤ √(P₁P₂)`; some beat lies in `[0, f_rep/2]`; `±f_ceo` give the same RF beats. Two tones: `\|a e^{2πi f₁t} + b e^{2πi f₂t}\|² = \|a\|² + \|b\|² + 2\|a\|\|b\| cos(2π(f₂ − f₁)t + arg b − arg a)` | `two_mul_combLine_sub`, `f2f_beat`, `conj_combField_mul_combField`, `norm_beatAmplitude_le`, `exists_abs_combLine_le`, `range_abs_combLine_neg`, `normSq_two_tones`, `normSq_two_tones_cos` | proved |
| Comb lines from a pulse train (Fourier series): for continuous `E` with `E(t+T) = e^{iΔφ}E(t)`, `E(t) = ∑ₙ cₙ e^{2πi (n/T + f_ceo) t}`, `f_ceo = Δφ/(2πT)`, `cₙ = (1/T)∫₀ᵀ e^{-2πi fₙ t}E`; Parseval `∑\|cₙ\|² = (1/T)∫₀ᵀ\|E\|²` | `lineCoeff`, `offsetFreq`, `lineCoeff_eq_fourierCoeffOn`, `QuasiPeriodic.hasSum_lines`, `QuasiPeriodic.hasSum_lineCoeff_sq` | proved; hypotheses: `Summable cₙ` for the pointwise sum, `E ∈ L²(0,T]` for Parseval |
| Line amplitudes (Poisson summation): `∑ₘ e^{2πi f_ceo mT} g(t − mT) = ∑ₙ (1/T) ĝ(fₙ) e^{2πi fₙ t}`; the train has phase step `2π f_ceo T`; the Fourier line amplitude is `cₙ = (1/T) ĝ(fₙ)`; the train is continuous; mean power `= ∑ₙ \|ĝ(fₙ)/T\|²`; `∑ₙ ĝ(fₙ)` converges if `ĝ = O(\|ν\|^{-c})`, `c > 1`, e.g. for a `C²` pulse with `g, g', g''` integrable | `pulseTrain`, `pulseTrain_quasiPeriodic`, `fourier_scaledEnvelope`, `pulseTrain_eq_tsum_lines`, `pulseTrain_eq_tsum_lines_of_contDiff`, `lineCoeff_pulseTrain`, `continuous_pulseTrain`, `pulseTrain_hasSum_lines`, `pulseTrain_hasSum_norm_sq`, `summable_fourier_combLine`, `fourier_isBigO_of_contDiff_two` | proved; hypotheses: `g` continuous, `g = O(\|t\|^{-b})` with `b > 1`; for the pointwise line sum also `ĝ = O(\|ν\|^{-c})`, `c > 1` (or `g` `C²` with integrable derivatives) |
| Finite trains: spectrum = array factor × `ĝ`; Dirichlet kernel `D_N` is `N` on the lines, zero at `f_rep/N` from a line, bounded between lines; `𝓕E_N/N → ĝ` on lines and `→ 0` off lines; symmetric trains converge to the infinite train | `trainOn`, `fourier_trainOn`, `dirichlet`, `dirichlet_mul`, `dirichlet_int`, `dirichlet_eq_zero`, `norm_dirichlet_le`, `norm_dirichlet_le_of_ne`, `tendsto_fourier_nPulseTrain_div_of_line`, `tendsto_fourier_nPulseTrain_div_of_not_line`, `tendsto_symmetricTrain` | proved; hypotheses: `g` integrable for the spectra, the pulse terms summable for the convergence to the infinite train |
| Origin of `f_ceo`: a cavity steady state `A(t)e^{iω_c t}` reproduced after one round trip of length `L` (envelope at `v_g`, carrier at `v_p`) is quasi-periodic with `T = L/v_g` and `Δφ = ω_c L (1/v_g − 1/v_p)`, so `f_ceo = Δφ/(2πT) = f_c (1 − v_g/v_p) = f_c (1 − n/n_g)` | `propagate`, `roundTripSlip`, `quasiPeriodic_of_steadyState`, `roundTripSlip_div`, `roundTripSlip_div_index` | proved; hypothesis: the steady-state round-trip model (no dispersion model derived) |
| Absolute frequency: from `f_cw − fₙ = ±f_beat`, a wavemeter reading within `f_rep/2` of `f_cw` fixes the mode number, `n = round((w − f_ceo ∓ f_beat)/f_rep)`, and so `f_cw` | `modeNumber_unique`, `modeNumber_eq_round`, `absoluteFrequency_eq` | proved; hypotheses: sign of the beat known (`f_cw − fₙ = σ f_beat`), wavemeter error `< f_rep/2` |
| 1D Paley–Wiener: ∫₋ᴿᴿ f(z)e^{iωz}dz is entire, so real-analytic in ω | `differentiable_fourierCompact`, `analyticAt_fourierCompact` | proved |
| Identity theorem for such transforms (equal on an open band ⇒ equal) | `eq_of_eqOn_interval` | proved |
| Several-variable Paley–Wiener: ∫ f e^{i z·φ} dμ (φ bounded μ-a.e.) is entire on ℂⁿ, its restriction to ℝⁿ real-analytic; in particular for f integrable on a bounded set with φ = id | `analyticOnNhd_fourierLaplace`, `analyticOnNhd_fourierBounded`, `analyticOnNhd_fourierBounded_restrict` | proved (Osgood's lemma from TauCeti) |
| Far field of a bounded source, extended homogeneously, is degree-0 homogeneous and real-analytic on ℝⁿ∖{0} | `farFieldExt_smul_pos`, `analyticOnNhd_farFieldExt`, `analyticOnNhd_farFieldExt_euclidean` | proved |
| Identity theorem on E∖{0}, dim E ≥ 2 (pointwise, `IsOpenPosMeasure` a.e., or lifted from an open patch on the unit sphere), for two independent sources | `eqOn_punctured_of_eqOn_open`, `eqOn_punctured_of_ae_eqOn_open`, `farFieldExt_eqOn_of_eqOn_open`, `farFieldExt_eqOn_of_eqOn_sphere_open`, `one_lt_rank_pi`, `one_lt_rank_pi_fin_three` | proved |
| Free-space Helmholtz Δu + κ²u = 0: solutions are real-analytic | `analyticOnNhd_of_helmholtz` | proved (harmonic ⇒ analytic from TauCeti) |
| Unique continuation for free-space Helmholtz on a connected open set | `eqOn_zero_of_helmholtz` | proved |
| Source-free Maxwell phasors with time factor `exp(−iωt)` and constant positive μ, ε. Each complex electric or magnetic component satisfies scalar Helmholtz with κ² = ω²με and is real-analytic in space. A component zero near one point vanishes throughout a connected open set. | `laplacian_phasorComponent`, `helmholtz_phasorComponent`, `analyticOnNhd_phasorComponent`, `analyticOnNhd_electricComponent`, `analyticOnNhd_magneticComponent`, `eqOn_zero_electricComponent`, `eqOn_zero_magneticComponent` | proved for a global Lean4EM Maxwell system with the field under study componentwise C² everywhere and the other field componentwise differentiable on the open set. Radiation conditions and scattering uniqueness remain separate. |
| A nonzero plane wave with ω = μ = ε = 1, E along x, H along y and propagation along z satisfies these hypotheses. | `unitPlaneWave`, `unitPlaneWave_electric_origin`, `unitPlaneWave_analytic` | proved |
| Shared angular mask, nonzero on an open patch (pointwise or a.e.), in dimension at least 2: retaining all components cannot create exact proportionality between different analytic exterior patterns | `exterior_components_proportional_of_common_mask`, `exterior_components_proportional_of_common_mask_ae` | exterior result; see [scope](APERTURE-SCOPE.md) |
| Common angular polarisation mixing: the same identity holds if the analyser is injective on a direction-dependent subspace (in particular the 2D transverse plane `k⊥ ⊂ ℂ³`, pointwise or a.e.) | `exterior_proportional_of_injective_analyser`, `exterior_proportional_of_injective_analyser_on`, `exterior_proportional_of_injective_analyser_on_ae`, `transverseSubspace`, `exterior_transverse_proportional_of_analyser`, `exterior_transverse_proportional_of_analyser_ae` | exterior result |
| Exterior patterns expressed as finite analytic combinations of bounded-source Fourier far fields are analytic | `analyticOnNhd_exterior_fourier_mix` | given the exterior representation |
| Abstract fixed-frequency radiation problem (locality, radiation condition, energy balance, Rellich + unique continuation as explicit hypotheses) | `RadiationModel`, `RadiationModel.trivialModel` (hypotheses jointly satisfiable) | framework |
| Uniqueness and disjoint-support cut-and-glue no-go (`farField F₁ ≠ c • farField F₂` and `\|𝒪\| < 1` for radiating disjoint sources) | `RadiationModel.uniqueness`, `RadiationModel.eqOn_zero_of_proportional_disjoint`, `RadiationModel.farField_ne_smul_of_disjoint`, `RadiationModel.norm_overlap_farField_lt_one_of_disjoint` | proved from the model's hypotheses, for closed and bounded supports in a connected space whose joint exterior is connected |
| Energy balance + passivity ⇒ zero far field | `farField_eq_zero_of_energy` | proved |

The rows on the Schmidt decomposition, Hong–Ou–Mandel interference and many-mode sources are for finitely
many modes. The Zou–Wang–Mandel rows hold for pair states in any inner product space, with finite ensembles.

No `sorry` and no added axioms: `scripts/CheckAxioms.lean` checks every declaration in the
library, including what it uses from TauCeti and Lean4EM, and fails unless it uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Related libraries

These libraries share one Physlib commit and one version of Lean and Mathlib, so they can be used together:

- [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics): general quantum
  mechanics, from square wells and spin to Bragg pulses and the CHSH inequality.
- [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms): trapped gases, condensates and
  collisions of cold atoms.
- [physlib_Relativity](https://github.com/TonyXTYan/physlib_Relativity): special relativity and light and
  orbits around a Schwarzschild black hole.

An overview of all four is at [tonyxtyan.github.io/lean](https://tonyxtyan.github.io/lean/).

## Building

```
lake exe cache get   # prebuilt Mathlib, if your network allows cache.mathlib.org
lake build
lake env lean scripts/CheckAxioms.lean
```

After a change to a statement or a docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit
`docs/`: the build fails if it is out of date. The website is made again when `main` changes.

CI (`.github/workflows/build.yml`) builds and checks axioms on every push and pull request,
using the prebuilt Mathlib cache; superseded runs are cancelled.

Notes for agents who change this library: [AGENTS.md](AGENTS.md). Settled decisions: `.ai/memory/results/`.

## Licence

Released under the Apache License 2.0, the same licence as Physlib; see [LICENSE](LICENSE).
