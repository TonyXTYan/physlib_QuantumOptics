# Bell correlations of a multi-pair source

Module `PhyslibQuantumOptics.Sources.PairBell`, source [`PhyslibQuantumOptics/Sources/PairBell.lean`](../../../PhyslibQuantumOptics/Sources/PairBell.lean).

## Overview

A source fills two pairs of modes, `(a₀, b₀)` and `(a₁, b₁)`, each with a two-mode squeezed vacuum
(for atoms: two back-to-back momentum pairs). Alice mixes her modes `a₀, a₁` on a beam splitter
`U`, Bob his modes `b₀, b₁` on `V`. Because the source sometimes makes more than one pair, the Bell
correlation is reduced. This file computes by how much, from the state.

## What is counted

The coincidence rate of Alice's output `i` and Bob's output `j` is the mean product of the two
atom (photon) numbers in one shot, `R i j = ⟨n_{a,i} n_{b,j}⟩ = ‖A_i B_j Ψ‖²`, where
`A_i = ∑ₖ U i k aₖ` and `B_j = ∑ₗ V j l bₗ` are the output annihilation operators (`outAmp`,
`coincRate`). The detectors count every quantum; `n` atoms against `m` atoms count as `nm`
coincidences. The correlation is normalised by the total coincidence rate:

  `E = (R₀₀ + R₁₁ - R₀₁ - R₁₀) / (R₀₀ + R₁₁ + R₀₁ + R₁₀)`.

## Results

* `coincRate_eq` : `R i j` for any splitters, any two gains and any pump phases.
* `bellCorr_eq` : for equal gains with `μ = sinh² r` quanta per mode,
  `E = (1 + μ)/(1 + 3μ) · E₁`, where `E₁` is the correlation of a single pair.
* `bragg`, `bellCorr_bragg` : for 50:50 splitters with phases `φ_A`, `φ_B` (Bragg pulses),
  `E = -(1 + μ)/(1 + 3μ) · cos(φ_A + φ_B - α)`.
* `visibility_eq_tanh`, `visibility_eq_crossCorrelation` : the factor is also `1/(1 + 2q)`,
  `q = tanh² r`, and `(g - 1)/(g + 1)` with `g = 2 + 1/μ` the cross-correlation
  `⟨n_a n_b⟩/(⟨n_a⟩⟨n_b⟩)` of one pair of modes (`crossCorrelation_tmsv`).
* `chsh_bragg` : at the best settings `S = 2√2 (1 + μ)/(1 + 3μ)`.
* `chsh_gt_two_iff`, `chsh_gt_two_iff_tanh`, `chsh_gt_two_iff_crossCorrelation` : `S > 2` iff
  `μ < (2√2 - 1)/7 ≈ 0.261`, iff `q < (√2 - 1)/2 ≈ 0.207`, iff `g > 3 + 2√2 ≈ 5.83`.
* `bellCorr_efficiency` : if both of Alice's detectors have efficiency `η_A` and both of Bob's
  `η_B`, the normalised correlation does not change.

## Hypotheses

Equal gain in the two pairs of modes (from `bellCorr_eq` on), no other modes, lossless splitters,
detectors that count every quantum and do not saturate. A detector of efficiency `η` is modelled by
`√η` on its annihilation operator, as in `DetectorEfficiency.lean`.

**Fair sampling.** `E` is normalised by the coincidences found, so `|S| ≤ 2` holds for local models
only if the total number detected on each side does not depend on that side's setting for any value
of the hidden variable (`Bell.abs_chsh_intensity_le_two` in `physlib_QuantumMechanics`). That
library also has the bound with every trial kept, and the proof that no other settings do better
than the ones used here (`Bell.exists_violation_iff`).

## A. The state and the output operators

### `PhyslibQuantumOptics.FourIdx`

Occupation numbers of the four modes, `((m₀, n₀), (m₁, n₁))`: `mₖ` in `aₖ`, `nₖ` in `bₖ`.

```lean
abbrev PhyslibQuantumOptics.FourIdx : Type
```

Definition:

```lean
abbrev FourIdx := (ℕ × ℕ) × (ℕ × ℕ)
```

### `PhyslibQuantumOptics.twoPairState`

Two independent squeezed vacua, `|tmsv r₀ u₀⟩ ⊗ |tmsv r₁ u₁⟩`, as amplitudes.

```lean
def PhyslibQuantumOptics.twoPairState (r₀ r₁ : ℝ) (u₀ u₁ : ℂ) (x : PhyslibQuantumOptics.FourIdx) : ℂ
```

Definition:

```lean
noncomputable def twoPairState (r₀ r₁ : ℝ) (u₀ u₁ : ℂ) (x : FourIdx) : ℂ :=
  tmsvFun r₀ u₀ x.1 * tmsvFun r₁ u₁ x.2
```

### `PhyslibQuantumOptics.lowerA`

Annihilation operator `aₖ` of Alice's mode `k`, on four-mode amplitudes.

```lean
def PhyslibQuantumOptics.lowerA (k : Fin 2) (Ψ : PhyslibQuantumOptics.FourIdx → ℂ)
  (x : PhyslibQuantumOptics.FourIdx) : ℂ
```

Definition:

```lean
noncomputable def lowerA (k : Fin 2) (Ψ : FourIdx → ℂ) (x : FourIdx) : ℂ :=
  if k = 0 then lowerS (fun p => Ψ (p, x.2)) x.1 else lowerS (fun p => Ψ (x.1, p)) x.2
```

### `PhyslibQuantumOptics.lowerB`

Annihilation operator `bₗ` of Bob's mode `l`, on four-mode amplitudes.

```lean
def PhyslibQuantumOptics.lowerB (l : Fin 2) (Ψ : PhyslibQuantumOptics.FourIdx → ℂ)
  (x : PhyslibQuantumOptics.FourIdx) : ℂ
```

Definition:

```lean
noncomputable def lowerB (l : Fin 2) (Ψ : FourIdx → ℂ) (x : FourIdx) : ℂ :=
  if l = 0 then lowerI (fun p => Ψ (p, x.2)) x.1 else lowerI (fun p => Ψ (x.1, p)) x.2
```

### `PhyslibQuantumOptics.outAmp`

`A_i B_j Ψ` for the output operators `A_i = ∑ₖ U i k aₖ`, `B_j = ∑ₗ V j l bₗ`.

```lean
def PhyslibQuantumOptics.outAmp (U V : PhyslibQuantumOptics.BeamSplitter)
  (Ψ : PhyslibQuantumOptics.FourIdx → ℂ) (i j : Fin 2) (x : PhyslibQuantumOptics.FourIdx) : ℂ
```

Definition:

```lean
noncomputable def outAmp (U V : BeamSplitter) (Ψ : FourIdx → ℂ) (i j : Fin 2) (x : FourIdx) : ℂ :=
  ∑ k, ∑ l, U.e i k * V.e j l * lowerA k (lowerB l Ψ) x
```

### `PhyslibQuantumOptics.coincRate`

Coincidence rate `⟨n_{a,i} n_{b,j}⟩ = ‖A_i B_j Ψ‖²` of Alice's output `i` and Bob's `j`.

```lean
def PhyslibQuantumOptics.coincRate (U V : PhyslibQuantumOptics.BeamSplitter)
  (Ψ : PhyslibQuantumOptics.FourIdx → ℂ) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def coincRate (U V : BeamSplitter) (Ψ : FourIdx → ℂ) (i j : Fin 2) : ℝ :=
  ∑' x, ‖outAmp U V Ψ i j x‖ ^ 2
```

### `PhyslibQuantumOptics.pairLower`

`ab` applied to one squeezed vacuum: `(n+1) c_{n+1}` on `|n, n⟩`.

```lean
def PhyslibQuantumOptics.pairLower (r : ℝ) (u : ℂ) : ℕ × ℕ → ℂ
```

Definition:

```lean
noncomputable def pairLower (r : ℝ) (u : ℂ) : ℕ × ℕ → ℂ := lowerS (lowerI (tmsvFun r u))
```

### `PhyslibQuantumOptics.lowerA_lowerB_twoPairState`

```lean
theorem PhyslibQuantumOptics.lowerA_lowerB_twoPairState (r₀ r₁ : ℝ) (u₀ u₁ : ℂ) (k l : Fin 2)
  (x : PhyslibQuantumOptics.FourIdx) :
  PhyslibQuantumOptics.lowerA k
      (PhyslibQuantumOptics.lowerB l (PhyslibQuantumOptics.twoPairState r₀ r₁ u₀ u₁)) x =
    if k = 0 then
      if l = 0 then
        PhyslibQuantumOptics.pairLower r₀ u₀ x.1 * PhyslibQuantumOptics.tmsvFun r₁ u₁ x.2
      else
        PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₀ u₀) x.1 *
          PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₁ u₁) x.2
    else
      if l = 0 then
        PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₀ u₀) x.1 *
          PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₁ u₁) x.2
      else PhyslibQuantumOptics.tmsvFun r₀ u₀ x.1 * PhyslibQuantumOptics.pairLower r₁ u₁ x.2
```

## B. Supports

### `PhyslibQuantumOptics.tmsvFun_ne`

```lean
theorem PhyslibQuantumOptics.tmsvFun_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2) :
  PhyslibQuantumOptics.tmsvFun r u p = 0
```

Hypotheses:

- `h : p.1 ≠ p.2`

### `PhyslibQuantumOptics.pairLower_ne`

```lean
theorem PhyslibQuantumOptics.pairLower_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2) :
  PhyslibQuantumOptics.pairLower r u p = 0
```

Hypotheses:

- `h : p.1 ≠ p.2`

### `PhyslibQuantumOptics.lowerS_ne`

```lean
theorem PhyslibQuantumOptics.lowerS_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 + 1 ≠ p.2) :
  PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r u) p = 0
```

Hypotheses:

- `h : p.1 + 1 ≠ p.2`

### `PhyslibQuantumOptics.lowerI_ne`

```lean
theorem PhyslibQuantumOptics.lowerI_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2 + 1) :
  PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r u) p = 0
```

Hypotheses:

- `h : p.1 ≠ p.2 + 1`

### `PhyslibQuantumOptics.norm_sq_split`

The three kinds of term never overlap, so their squared moduli add.

```lean
theorem PhyslibQuantumOptics.norm_sq_split (r₀ r₁ : ℝ) (u₀ u₁ x y z w : ℂ) (p q : ℕ × ℕ) :
  ‖x * (PhyslibQuantumOptics.pairLower r₀ u₀ p * PhyslibQuantumOptics.tmsvFun r₁ u₁ q) +
            z *
              (PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₀ u₀) p *
                PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₁ u₁) q) +
          (w *
              (PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₀ u₀) p *
                PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₁ u₁) q) +
            y * (PhyslibQuantumOptics.tmsvFun r₀ u₀ p * PhyslibQuantumOptics.pairLower r₁ u₁ q))‖ ^
      2 =
    ‖x * (PhyslibQuantumOptics.pairLower r₀ u₀ p * PhyslibQuantumOptics.tmsvFun r₁ u₁ q) +
              y * (PhyslibQuantumOptics.tmsvFun r₀ u₀ p * PhyslibQuantumOptics.pairLower r₁ u₁ q)‖ ^
          2 +
        ‖z‖ ^ 2 *
          (‖PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₀ u₀) p‖ ^ 2 *
            ‖PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₁ u₁) q‖ ^ 2) +
      ‖w‖ ^ 2 *
        (‖PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r₀ u₀) p‖ ^ 2 *
          ‖PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r₁ u₁) q‖ ^ 2)
```

## C. Moments of one squeezed vacuum

### `PhyslibQuantumOptics.hasSum_normSq_lowerS`

```lean
theorem PhyslibQuantumOptics.hasSum_normSq_lowerS (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  HasSum (fun p => ‖PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.tmsvFun r u) p‖ ^ 2)
    (Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.hasSum_normSq_lowerI`

```lean
theorem PhyslibQuantumOptics.hasSum_normSq_lowerI (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  HasSum (fun p => ‖PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.tmsvFun r u) p‖ ^ 2)
    (Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.pairLower_diag`

```lean
theorem PhyslibQuantumOptics.pairLower_diag (r : ℝ) {u : ℂ} (n : ℕ) :
  PhyslibQuantumOptics.pairLower r u (n, n) = (↑n + 1) * PhyslibQuantumOptics.tmsvAmp r u (n + 1)
```

### `PhyslibQuantumOptics.hasSum_normSq_pairLower`

`‖ab ψ‖² = ⟨n_a n_b⟩ = 2μ² + μ`.

```lean
theorem PhyslibQuantumOptics.hasSum_normSq_pairLower (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  HasSum (fun p => ‖PhyslibQuantumOptics.pairLower r u p‖ ^ 2)
    (2 * Real.sinh r ^ 4 + Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.hasSum_pairAmplitude`

The pair amplitude `⟨ψ| ab |ψ⟩ = u sinh r cosh r`.

```lean
theorem PhyslibQuantumOptics.hasSum_pairAmplitude (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  HasSum
    (fun p =>
      (starRingEnd ℂ) (PhyslibQuantumOptics.tmsvFun r u p) * PhyslibQuantumOptics.pairLower r u p)
    (u * ↑(Real.sinh r * Real.cosh r))
```

Hypotheses:

- `hu : ‖u‖ = 1`

## D. The coincidence rate

### `PhyslibQuantumOptics.hasSum_mul_mul`

Products of sums over the two pairs of modes.

```lean
theorem PhyslibQuantumOptics.hasSum_mul_mul {f g : ℕ × ℕ → ℝ} {s t : ℝ} (hf : ∀ (p : ℕ × ℕ), 0 ≤ f p)
  (hg : ∀ (p : ℕ × ℕ), 0 ≤ g p) (hs : HasSum f s) (ht : HasSum g t) :
  HasSum (fun p => f p.1 * g p.2) (s * t)
```

Hypotheses:

- `hf : ∀ (p : ℕ × ℕ), 0 ≤ f p`
- `hg : ∀ (p : ℕ × ℕ), 0 ≤ g p`
- `hs : HasSum f s`
- `ht : HasSum g t`

### `PhyslibQuantumOptics.hasSum_re_mul_mul`

```lean
theorem PhyslibQuantumOptics.hasSum_re_mul_mul {f g : ℕ × ℕ → ℂ} {s t : ℂ} (z : ℂ) (hs : HasSum f s)
  (ht : HasSum g t) : HasSum (fun p => (z * (f p.1 * g p.2)).re) (z * (s * t)).re
```

Hypotheses:

- `hs : HasSum f s`
- `ht : HasSum g t`

### `PhyslibQuantumOptics.hasSum_crossTerm`

The interference term of the two ways to lose one pair.

```lean
theorem PhyslibQuantumOptics.hasSum_crossTerm (r₀ r₁ : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
  (z : ℂ) :
  HasSum
    (fun p =>
      (z *
          ((starRingEnd ℂ) (PhyslibQuantumOptics.pairLower r₀ u₀ p.1) *
              PhyslibQuantumOptics.tmsvFun r₀ u₀ p.1 *
            ((starRingEnd ℂ) (PhyslibQuantumOptics.tmsvFun r₁ u₁ p.2) *
              PhyslibQuantumOptics.pairLower r₁ u₁ p.2))).re)
    ((z * ((starRingEnd ℂ) u₀ * u₁)).re *
      (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁)))
```

Hypotheses:

- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

### `PhyslibQuantumOptics.norm_sq_two_terms`

`|xa + yb|² = |x|²|a|² + |y|²|b|² + 2 Re(conj x y · conj a b)`.

```lean
theorem PhyslibQuantumOptics.norm_sq_two_terms (x y a b : ℂ) :
  ‖x * a + y * b‖ ^ 2 =
    ‖x‖ ^ 2 * ‖a‖ ^ 2 + ‖y‖ ^ 2 * ‖b‖ ^ 2 + 2 * ((starRingEnd ℂ) x * y * ((starRingEnd ℂ) a * b)).re
```

### `PhyslibQuantumOptics.hasSum_pairTerm`

Sum over the four modes of the interference of the two ways to lose one pair.

```lean
theorem PhyslibQuantumOptics.hasSum_pairTerm (r₀ r₁ : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
  (x y : ℂ) :
  HasSum
    (fun p =>
      ‖x * (PhyslibQuantumOptics.pairLower r₀ u₀ p.1 * PhyslibQuantumOptics.tmsvFun r₁ u₁ p.2) +
            y *
              (PhyslibQuantumOptics.tmsvFun r₀ u₀ p.1 * PhyslibQuantumOptics.pairLower r₁ u₁ p.2)‖ ^
        2)
    (‖x‖ ^ 2 * (2 * Real.sinh r₀ ^ 4 + Real.sinh r₀ ^ 2) +
        ‖y‖ ^ 2 * (2 * Real.sinh r₁ ^ 4 + Real.sinh r₁ ^ 2) +
      2 * ((starRingEnd ℂ) (x * u₀) * (y * u₁)).re *
        (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁)))
```

Hypotheses:

- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

### `PhyslibQuantumOptics.coincRate_eq`

**The coincidence rate** `⟨n_{a,i} n_{b,j}⟩` for two squeezed vacua with gains `r₀, r₁` and
pump phases `u₀, u₁`, and any beam splitters.

```lean
theorem PhyslibQuantumOptics.coincRate_eq (U V : PhyslibQuantumOptics.BeamSplitter) (r₀ r₁ : ℝ) {u₀ u₁ : ℂ}
  (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (i j : Fin 2) :
  HasSum
    (fun x =>
      ‖PhyslibQuantumOptics.outAmp U V (PhyslibQuantumOptics.twoPairState r₀ r₁ u₀ u₁) i j x‖ ^ 2)
    (‖U.e i 0 * V.e j 0‖ ^ 2 * (2 * Real.sinh r₀ ^ 4 + Real.sinh r₀ ^ 2) +
            ‖U.e i 1 * V.e j 1‖ ^ 2 * (2 * Real.sinh r₁ ^ 4 + Real.sinh r₁ ^ 2) +
          2 * ((starRingEnd ℂ) (U.e i 0 * V.e j 0 * u₀) * (U.e i 1 * V.e j 1 * u₁)).re *
            (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁)) +
        ‖U.e i 0 * V.e j 1‖ ^ 2 * (Real.sinh r₀ ^ 2 * Real.sinh r₁ ^ 2) +
      ‖U.e i 1 * V.e j 0‖ ^ 2 * (Real.sinh r₀ ^ 2 * Real.sinh r₁ ^ 2))
```

Hypotheses:

- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

## E. The Bell correlation

### `PhyslibQuantumOptics.normCorr`

The normalised correlation `(R₀₀ + R₁₁ - R₀₁ - R₁₀)/(R₀₀ + R₁₁ + R₀₁ + R₁₀)`.

```lean
def PhyslibQuantumOptics.normCorr (R : Fin 2 → Fin 2 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def normCorr (R : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (R 0 0 + R 1 1 - R 0 1 - R 1 0) / (R 0 0 + R 1 1 + R 0 1 + R 1 0)
```

### `PhyslibQuantumOptics.singlePairProb`

Outcome probability of a single pair `(u₀|0⟩|0⟩ + u₁|1⟩|1⟩)/√2` behind the splitters.

```lean
def PhyslibQuantumOptics.singlePairProb (U V : PhyslibQuantumOptics.BeamSplitter) (u₀ u₁ : ℂ)
  (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def singlePairProb (U V : BeamSplitter) (u₀ u₁ : ℂ) (i j : Fin 2) : ℝ :=
  ‖U.e i 0 * V.e j 0 * u₀ + U.e i 1 * V.e j 1 * u₁‖ ^ 2 / 2
```

### `PhyslibQuantumOptics.bellCorr`

Correlation of the double-squeezed state behind two splitters.

```lean
def PhyslibQuantumOptics.bellCorr (U V : PhyslibQuantumOptics.BeamSplitter) (r : ℝ) (u₀ u₁ : ℂ) : ℝ
```

Definition:

```lean
noncomputable def bellCorr (U V : BeamSplitter) (r : ℝ) (u₀ u₁ : ℂ) : ℝ :=
  normCorr (coincRate U V (twoPairState r r u₀ u₁))
```

### `PhyslibQuantumOptics.pairVisibility`

The reduction of the fringe by extra pairs, `(1 + μ)/(1 + 3μ)`.

```lean
def PhyslibQuantumOptics.pairVisibility (μ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairVisibility (μ : ℝ) : ℝ := (1 + μ) / (1 + 3 * μ)
```

### `PhyslibQuantumOptics.e_sq_sum`

```lean
theorem PhyslibQuantumOptics.e_sq_sum (U : PhyslibQuantumOptics.BeamSplitter) (i : Fin 2) :
  ‖U.e i 0‖ ^ 2 + ‖U.e i 1‖ ^ 2 = 1
```

### `PhyslibQuantumOptics.coincRate_equal_gain`

With equal gains, `R i j = μ² + 2μ(1 + μ) P₁(i, j)`: an uncorrelated floor from different pairs
plus the single-pair signal.

```lean
theorem PhyslibQuantumOptics.coincRate_equal_gain (U V : PhyslibQuantumOptics.BeamSplitter) (r : ℝ)
  {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (i j : Fin 2) :
  PhyslibQuantumOptics.coincRate U V (PhyslibQuantumOptics.twoPairState r r u₀ u₁) i j =
    (Real.sinh r ^ 2) ^ 2 +
      2 * Real.sinh r ^ 2 * (1 + Real.sinh r ^ 2) *
        PhyslibQuantumOptics.singlePairProb U V u₀ u₁ i j
```

Hypotheses:

- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

### `PhyslibQuantumOptics.sum_singlePairProb`

```lean
theorem PhyslibQuantumOptics.sum_singlePairProb (U V : PhyslibQuantumOptics.BeamSplitter) {u₀ u₁ : ℂ}
  (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) :
  PhyslibQuantumOptics.singlePairProb U V u₀ u₁ 0 0 +
          PhyslibQuantumOptics.singlePairProb U V u₀ u₁ 1 1 +
        PhyslibQuantumOptics.singlePairProb U V u₀ u₁ 0 1 +
      PhyslibQuantumOptics.singlePairProb U V u₀ u₁ 1 0 =
    1
```

Hypotheses:

- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

### `PhyslibQuantumOptics.bellCorr_eq`

**Extra pairs lower the Bell correlation by `(1 + μ)/(1 + 3μ)`**, `μ = sinh² r` the mean number
per mode, for any two lossless splitters.

```lean
theorem PhyslibQuantumOptics.bellCorr_eq (U V : PhyslibQuantumOptics.BeamSplitter) {r : ℝ} (hr : r ≠ 0)
  {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) :
  PhyslibQuantumOptics.bellCorr U V r u₀ u₁ =
    PhyslibQuantumOptics.pairVisibility (Real.sinh r ^ 2) *
      PhyslibQuantumOptics.normCorr (PhyslibQuantumOptics.singlePairProb U V u₀ u₁)
```

Hypotheses:

- `hr : r ≠ 0`
- `h0 : ‖u₀‖ = 1`
- `h1 : ‖u₁‖ = 1`

## F. Bragg splitters and the CHSH value

### `PhyslibQuantumOptics.cis`

The phase factor `e^{iφ}`.

```lean
def PhyslibQuantumOptics.cis (φ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def cis (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)
```

### `PhyslibQuantumOptics.norm_cis`

```lean
theorem PhyslibQuantumOptics.norm_cis (φ : ℝ) : ‖PhyslibQuantumOptics.cis φ‖ = 1
```

### `PhyslibQuantumOptics.cis_mul`

```lean
theorem PhyslibQuantumOptics.cis_mul (φ θ : ℝ) :
  PhyslibQuantumOptics.cis φ * PhyslibQuantumOptics.cis θ = PhyslibQuantumOptics.cis (φ + θ)
```

### `PhyslibQuantumOptics.cis_zero`

```lean
theorem PhyslibQuantumOptics.cis_zero : PhyslibQuantumOptics.cis 0 = 1
```

### `PhyslibQuantumOptics.conj_cis`

```lean
theorem PhyslibQuantumOptics.conj_cis (φ : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumOptics.cis φ) = PhyslibQuantumOptics.cis (-φ)
```

### `PhyslibQuantumOptics.cis_re`

```lean
theorem PhyslibQuantumOptics.cis_re (φ : ℝ) : (PhyslibQuantumOptics.cis φ).re = Real.cos φ
```

### `PhyslibQuantumOptics.bragg`

**The Bragg splitter** with laser phase `φ`: `(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]`. It is
the resonant `π/2` pulse solved in `physlib_QuantumMechanics` (`Bragg.pulse_half`).

```lean
def PhyslibQuantumOptics.bragg (φ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
noncomputable def bragg (φ : ℝ) : BeamSplitter :=
  ⟨⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, -(Complex.I * cis (-φ)); -(Complex.I * cis φ), 1], by
    have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, half_sq]; norm_num
    have hp : cis φ * cis (-φ) = 1 := by rw [cis_mul, add_neg_cancel, cis_zero]
    have cs : conj ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.star_apply, RCLike.star_def, map_mul,
        map_neg, map_one, cs, Complex.conj_I, conj_cis, neg_neg, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] <;>
      generalize ((Real.sqrt 2 / 2 : ℝ) : ℂ) = s at hs ⊢
    · linear_combination 2 * hs + s * s * hp - s * s * cis φ * cis (-φ) * Complex.I_sq
    · ring
    · ring
    · linear_combination 2 * hs + s * s * hp - s * s * cis φ * cis (-φ) * Complex.I_sq⟩⟩
```

### `PhyslibQuantumOptics.bragg_e`

```lean
theorem PhyslibQuantumOptics.bragg_e (φ : ℝ) (i k : Fin 2) :
  (PhyslibQuantumOptics.bragg φ).e i k =
    ↑(√2 / 2) *
      if i = k then 1
      else
        if i = 0 then -(Complex.I * PhyslibQuantumOptics.cis (-φ))
        else -(Complex.I * PhyslibQuantumOptics.cis φ)
```

### `PhyslibQuantumOptics.norm_sq_one_sub_cis`

```lean
theorem PhyslibQuantumOptics.norm_sq_one_sub_cis (θ : ℝ) :
  ‖1 - PhyslibQuantumOptics.cis θ‖ ^ 2 = 2 - 2 * Real.cos θ
```

### `PhyslibQuantumOptics.norm_sq_one_add_cis`

```lean
theorem PhyslibQuantumOptics.norm_sq_one_add_cis (θ : ℝ) :
  ‖1 + PhyslibQuantumOptics.cis θ‖ ^ 2 = 2 + 2 * Real.cos θ
```

### `PhyslibQuantumOptics.singlePairProb_bragg`

Outcome probabilities of a single pair behind Bragg splitters.

```lean
theorem PhyslibQuantumOptics.singlePairProb_bragg (φA φB α : ℝ) (i j : Fin 2) :
  PhyslibQuantumOptics.singlePairProb (PhyslibQuantumOptics.bragg φA)
      (PhyslibQuantumOptics.bragg φB) 1 (PhyslibQuantumOptics.cis α) i j =
    (1 - (if i = j then 1 else -1) * Real.cos (φA + φB - α)) / 4
```

### `PhyslibQuantumOptics.normCorr_singlePair_bragg`

A single pair behind Bragg splitters: `E₁ = -cos(φ_A + φ_B - α)`.

```lean
theorem PhyslibQuantumOptics.normCorr_singlePair_bragg (φA φB α : ℝ) :
  PhyslibQuantumOptics.normCorr
      (PhyslibQuantumOptics.singlePairProb (PhyslibQuantumOptics.bragg φA)
        (PhyslibQuantumOptics.bragg φB) 1 (PhyslibQuantumOptics.cis α)) =
    -Real.cos (φA + φB - α)
```

### `PhyslibQuantumOptics.bellCorr_bragg`

**The Bell correlation of a multi-pair source with Bragg splitters**:
`E(φ_A, φ_B) = -(1 + μ)/(1 + 3μ) · cos(φ_A + φ_B - α)`, `μ = sinh² r`.

```lean
theorem PhyslibQuantumOptics.bellCorr_bragg {r : ℝ} (hr : r ≠ 0) (φA φB α : ℝ) :
  PhyslibQuantumOptics.bellCorr (PhyslibQuantumOptics.bragg φA) (PhyslibQuantumOptics.bragg φB) r 1
      (PhyslibQuantumOptics.cis α) =
    PhyslibQuantumOptics.pairVisibility (Real.sinh r ^ 2) * -Real.cos (φA + φB - α)
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibQuantumOptics.visibility_eq_tanh`

`(1 + μ)/(1 + 3μ) = 1/(1 + 2q)` with `q = tanh² r` (fraction of pair events with more than one
pair, `multiPairFraction`).

```lean
theorem PhyslibQuantumOptics.visibility_eq_tanh (r : ℝ) :
  PhyslibQuantumOptics.pairVisibility (Real.sinh r ^ 2) = 1 / (1 + 2 * Real.tanh r ^ 2)
```

### `PhyslibQuantumOptics.visibility_eq_crossCorrelation`

`(1 + μ)/(1 + 3μ) = (g - 1)/(g + 1)` with `g = 2 + 1/μ` the cross-correlation of one pair of
modes.

```lean
theorem PhyslibQuantumOptics.visibility_eq_crossCorrelation {μ : ℝ} (hμ : 0 < μ) :
  PhyslibQuantumOptics.pairVisibility μ = (2 + 1 / μ - 1) / (2 + 1 / μ + 1)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibQuantumOptics.chsh_bragg`

**CHSH value of the multi-pair source** at Alice's phases `α, α + π/2` and Bob's
`3π/4, 5π/4`: `S = 2√2 (1 + μ)/(1 + 3μ)`.

```lean
theorem PhyslibQuantumOptics.chsh_bragg {r : ℝ} (hr : r ≠ 0) (α : ℝ) :
  PhyslibQuantumOptics.bellCorr (PhyslibQuantumOptics.bragg α)
            (PhyslibQuantumOptics.bragg (3 * Real.pi / 4)) r 1 (PhyslibQuantumOptics.cis α) +
          PhyslibQuantumOptics.bellCorr (PhyslibQuantumOptics.bragg α)
            (PhyslibQuantumOptics.bragg (5 * Real.pi / 4)) r 1 (PhyslibQuantumOptics.cis α) +
        PhyslibQuantumOptics.bellCorr (PhyslibQuantumOptics.bragg (α + Real.pi / 2))
          (PhyslibQuantumOptics.bragg (3 * Real.pi / 4)) r 1 (PhyslibQuantumOptics.cis α) -
      PhyslibQuantumOptics.bellCorr (PhyslibQuantumOptics.bragg (α + Real.pi / 2))
        (PhyslibQuantumOptics.bragg (5 * Real.pi / 4)) r 1 (PhyslibQuantumOptics.cis α) =
    2 * √2 * PhyslibQuantumOptics.pairVisibility (Real.sinh r ^ 2)
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibQuantumOptics.chsh_gt_two_iff`

**How many extra pairs a CHSH violation allows**: `S > 2` iff the mean number per mode is below
`(2√2 - 1)/7 ≈ 0.261`.

```lean
theorem PhyslibQuantumOptics.chsh_gt_two_iff {μ : ℝ} (hμ : 0 ≤ μ) :
  2 < 2 * √2 * PhyslibQuantumOptics.pairVisibility μ ↔ μ < (2 * √2 - 1) / 7
```

Hypotheses:

- `hμ : 0 ≤ μ`

### `PhyslibQuantumOptics.chsh_gt_two_iff_tanh`

The same threshold in terms of `q = tanh² r`: `q < (√2 - 1)/2 ≈ 0.207`.

```lean
theorem PhyslibQuantumOptics.chsh_gt_two_iff_tanh (r : ℝ) :
  2 < 2 * √2 * PhyslibQuantumOptics.pairVisibility (Real.sinh r ^ 2) ↔
    Real.tanh r ^ 2 < (√2 - 1) / 2
```

### `PhyslibQuantumOptics.chsh_gt_two_iff_crossCorrelation`

The same threshold in terms of the cross-correlation `g = 2 + 1/μ`: `g > 3 + 2√2 ≈ 5.83`.

```lean
theorem PhyslibQuantumOptics.chsh_gt_two_iff_crossCorrelation {μ : ℝ} (hμ : 0 < μ) :
  2 < 2 * √2 * PhyslibQuantumOptics.pairVisibility μ ↔ 3 + 2 * √2 < 2 + 1 / μ
```

Hypotheses:

- `hμ : 0 < μ`

## G. Detector efficiency

### `PhyslibQuantumOptics.coincRateEff`

Coincidence rate with detectors of efficiency `ηA i`, `ηB j`: each output annihilation operator
carries `√η`.

```lean
def PhyslibQuantumOptics.coincRateEff (ηA ηB : Fin 2 → ℝ) (U V : PhyslibQuantumOptics.BeamSplitter)
  (Ψ : PhyslibQuantumOptics.FourIdx → ℂ) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def coincRateEff (ηA ηB : Fin 2 → ℝ) (U V : BeamSplitter) (Ψ : FourIdx → ℂ)
    (i j : Fin 2) : ℝ :=
  ∑' x, ‖(Real.sqrt (ηA i) * Real.sqrt (ηB j) : ℂ) * outAmp U V Ψ i j x‖ ^ 2
```

### `PhyslibQuantumOptics.coincRateEff_eq`

Efficiencies multiply the coincidence rate.

```lean
theorem PhyslibQuantumOptics.coincRateEff_eq {ηA ηB : Fin 2 → ℝ} (hA : ∀ (i : Fin 2), 0 ≤ ηA i)
  (hB : ∀ (j : Fin 2), 0 ≤ ηB j) (U V : PhyslibQuantumOptics.BeamSplitter)
  (Ψ : PhyslibQuantumOptics.FourIdx → ℂ) (i j : Fin 2) :
  PhyslibQuantumOptics.coincRateEff ηA ηB U V Ψ i j =
    ηA i * ηB j * PhyslibQuantumOptics.coincRate U V Ψ i j
```

Hypotheses:

- `hA : ∀ (i : Fin 2), 0 ≤ ηA i`
- `hB : ∀ (j : Fin 2), 0 ≤ ηB j`

### `PhyslibQuantumOptics.bellCorr_efficiency`

**Loss does not change the normalised correlation** when the two detectors on each side are
equally efficient. This is the place where fair sampling enters: the lost atoms are left out of
the normalisation.

```lean
theorem PhyslibQuantumOptics.bellCorr_efficiency {ηA ηB : ℝ} (hA : 0 < ηA) (hB : 0 < ηB)
  (U V : PhyslibQuantumOptics.BeamSplitter) (Ψ : PhyslibQuantumOptics.FourIdx → ℂ) :
  PhyslibQuantumOptics.normCorr
      (PhyslibQuantumOptics.coincRateEff (fun x => ηA) (fun x => ηB) U V Ψ) =
    PhyslibQuantumOptics.normCorr (PhyslibQuantumOptics.coincRate U V Ψ)
```

Hypotheses:

- `hA : 0 < ηA`
- `hB : 0 < ηB`
