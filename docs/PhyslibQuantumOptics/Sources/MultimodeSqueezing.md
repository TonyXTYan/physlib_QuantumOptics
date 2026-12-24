# Many independently squeezed pairs of modes

Module `PhyslibQuantumOptics.Sources.MultimodeSqueezing`, source [`PhyslibQuantumOptics/Sources/MultimodeSqueezing.lean`](../../../PhyslibQuantumOptics/Sources/MultimodeSqueezing.lean).

## Overview

`PairStatistics.lean` treats a source with many Schmidt modes under the hypotheses that the mode
numbers are independent, square-integrable and thermal, with means proportional to the Schmidt
weights at low gain. Here those hypotheses are derived for the product state `⨂ₖ |tmsv rₖ⟩`, one
two-mode squeezed vacuum for each Schmidt mode.

## Results

* `squeezedNumbers` : the joint distribution of the pair numbers; `squeezedNumbers_singleton` : it
  is the Born rule `∏ₖ |⟨Nₖ, Nₖ | tmsv rₖ⟩|²` of the product state.
* `memLp_number`, `integral_number`, `thermal_number`, `indepFun_number` : the hypotheses of
  `g2_sum_indep`, proved, with `E[nₖ] = sinh² rₖ`.
* `g2_squeezed` : `g⁽²⁾ = 1 + ∑ₖ sinh⁴ rₖ / (∑ₖ sinh² rₖ)²` for one arm, at any gain.
* `tendsto_g2_lowGain`, `tendsto_g2_schmidt` : with `rₖ = x sₖ`, `g⁽²⁾ → 1 + ∑ sₖ⁴/(∑ sₖ²)²` as
  `x → 0`, which is `1 + 1/K` when `sₖ` are the Schmidt coefficients of the pair state.

## Hypotheses

The source is a product of two-mode squeezers, one for each Schmidt mode, with gains `x sₖ`. That a
quadratic pump Hamiltonian splits this way (Bloch–Messiah) is not proved here.

### `PhyslibQuantumOptics.thermalPMF`

The thermal distribution as a probability mass function on `ℕ`.

```lean
def PhyslibQuantumOptics.thermalPMF (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : PMF ℕ
```

Definition:

```lean
noncomputable def thermalPMF (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (pairProb q n), by
    have hs := hasSum_pairProb h0 h1
    have hn : ∀ n, 0 ≤ pairProb q n := fun n => by
      have : 0 ≤ 1 - q := by linarith
      unfold pairProb; positivity
    have := ENNReal.ofReal_tsum_of_nonneg hn hs.summable
    rw [hs.tsum_eq, ENNReal.ofReal_one] at this
    rw [this]
    exact CompleteLattice.summable.hasSum⟩
```

### `PhyslibQuantumOptics.pairProb_nonneg`

```lean
theorem PhyslibQuantumOptics.pairProb_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
  0 ≤ PhyslibQuantumOptics.pairProb q n
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.thermalPMF_apply`

```lean
theorem PhyslibQuantumOptics.thermalPMF_apply {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
  (PhyslibQuantumOptics.thermalPMF q h0 h1) n = ENNReal.ofReal (PhyslibQuantumOptics.pairProb q n)
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.integral_thermal`

Averages over the thermal distribution are sums against `pairProb`.

```lean
theorem PhyslibQuantumOptics.integral_thermal {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) {f : ℕ → ℝ}
  (hf : ∀ (n : ℕ), 0 ≤ f n) {s : ℝ}
  (hs : HasSum (fun n => f n * PhyslibQuantumOptics.pairProb q n) s) :
  MeasureTheory.Integrable f (PhyslibQuantumOptics.thermalPMF q h0 h1).toMeasure ∧
    ∫ (n : ℕ), f n ∂(PhyslibQuantumOptics.thermalPMF q h0 h1).toMeasure = s
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`
- `hf : ∀ (n : ℕ), 0 ≤ f n`
- `hs : HasSum (fun n => f n * PhyslibQuantumOptics.pairProb q n) s`

### `PhyslibQuantumOptics.hasSum_sq_pairProb`

```lean
theorem PhyslibQuantumOptics.hasSum_sq_pairProb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => ↑n ^ 2 * PhyslibQuantumOptics.pairProb q n) (2 * (q / (1 - q)) ^ 2 + q / (1 - q))
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.squeezedNumbers`

Joint distribution of the pair numbers of independently squeezed mode pairs with gains `rₖ`.

```lean
def PhyslibQuantumOptics.squeezedNumbers.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) :
  MeasureTheory.Measure (κ → ℕ)
```

Definition:

```lean
noncomputable def squeezedNumbers (r : κ → ℝ) : Measure (κ → ℕ) :=
  Measure.pi fun k => (thermalPMF (Real.tanh (r k) ^ 2) (tanh_sq_nonneg _)
    (tanh_sq_lt_one _)).toMeasure
```

### `PhyslibQuantumOptics.instIsProbabilityMeasureForallNatSqueezedNumbers`

```lean
instance PhyslibQuantumOptics.instIsProbabilityMeasureForallNatSqueezedNumbers.{u_1} {κ : Type u_1}
  [Fintype κ] (r : κ → ℝ) :
  MeasureTheory.IsProbabilityMeasure (PhyslibQuantumOptics.squeezedNumbers r)
```

### `PhyslibQuantumOptics.squeezedNumbers_singleton`

**Born rule for the product state** `⨂ₖ |tmsv rₖ uₖ⟩`: the probability of `Nₖ` pairs in each
mode pair `k` is `∏ₖ |⟨Nₖ, Nₖ | tmsv rₖ uₖ⟩|²`.

```lean
theorem PhyslibQuantumOptics.squeezedNumbers_singleton.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ)
  (u : κ → ℂ) (hu : ∀ (k : κ), ‖u k‖ = 1) (N : κ → ℕ) :
  (PhyslibQuantumOptics.squeezedNumbers r) {N} =
    ENNReal.ofReal (∏ k, ‖↑(PhyslibQuantumOptics.tmsv (r k) (u k) ⋯) (N k, N k)‖ ^ 2)
```

Hypotheses:

- `hu : ∀ (k : κ), ‖u k‖ = 1`

### `PhyslibQuantumOptics.integral_squeezedNumbers`

An average over one mode's number, in the joint distribution.

```lean
theorem PhyslibQuantumOptics.integral_squeezedNumbers.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) (k : κ)
  {f : ℕ → ℝ} (hf : ∀ (n : ℕ), 0 ≤ f n) {s : ℝ}
  (hs : HasSum (fun n => f n * PhyslibQuantumOptics.pairProb (Real.tanh (r k) ^ 2) n) s) :
  MeasureTheory.Integrable (fun ω => f (ω k)) (PhyslibQuantumOptics.squeezedNumbers r) ∧
    ∫ (ω : κ → ℕ), f (ω k) ∂PhyslibQuantumOptics.squeezedNumbers r = s
```

Hypotheses:

- `hf : ∀ (n : ℕ), 0 ≤ f n`
- `hs : HasSum (fun n => f n * PhyslibQuantumOptics.pairProb (Real.tanh (r k) ^ 2) n) s`

### `PhyslibQuantumOptics.memLp_number`

```lean
theorem PhyslibQuantumOptics.memLp_number.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) (k : κ) :
  MeasureTheory.MemLp (fun ω => ↑(ω k)) 2 (PhyslibQuantumOptics.squeezedNumbers r)
```

### `PhyslibQuantumOptics.integral_number`

`E[nₖ] = sinh² rₖ`.

```lean
theorem PhyslibQuantumOptics.integral_number.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) (k : κ) :
  ∫ (ω : κ → ℕ), ↑(ω k) ∂PhyslibQuantumOptics.squeezedNumbers r = Real.sinh (r k) ^ 2
```

### `PhyslibQuantumOptics.thermal_number`

Each mode is thermal: `E[nₖ(nₖ - 1)] = 2 E[nₖ]²`.

```lean
theorem PhyslibQuantumOptics.thermal_number.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) (k : κ) :
  ∫ (ω : κ → ℕ), ↑(ω k) * (↑(ω k) - 1) ∂PhyslibQuantumOptics.squeezedNumbers r =
    2 * (∫ (ω : κ → ℕ), ↑(ω k) ∂PhyslibQuantumOptics.squeezedNumbers r) ^ 2
```

### `PhyslibQuantumOptics.indepFun_number`

The mode numbers are pairwise independent.

```lean
theorem PhyslibQuantumOptics.indepFun_number.{u_1} {κ : Type u_1} [Fintype κ] (r : κ → ℝ) :
  Pairwise fun j k =>
    ProbabilityTheory.IndepFun (fun ω => ↑(ω j)) (fun ω => ↑(ω k))
      (PhyslibQuantumOptics.squeezedNumbers r)
```

### `PhyslibQuantumOptics.g2_squeezed`

**`g⁽²⁾` of one arm of a multimode squeezed source**, at any gain:
`1 + ∑ₖ sinh⁴ rₖ / (∑ₖ sinh² rₖ)²`.

```lean
theorem PhyslibQuantumOptics.g2_squeezed.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ] (r : κ → ℝ)
  (hr : ∃ k, r k ≠ 0) :
  (∫ (ω : κ → ℕ), (∑ k, ↑(ω k)) * (∑ k, ↑(ω k) - 1) ∂PhyslibQuantumOptics.squeezedNumbers r) /
      (∫ (ω : κ → ℕ), ∑ k, ↑(ω k) ∂PhyslibQuantumOptics.squeezedNumbers r) ^ 2 =
    1 + (∑ k, Real.sinh (r k) ^ 4) / (∑ k, Real.sinh (r k) ^ 2) ^ 2
```

Hypotheses:

- `hr : ∃ k, r k ≠ 0`

### `PhyslibQuantumOptics.tendsto_g2_lowGain`

**Low gain.** With gains `rₖ = x sₖ`, `g⁽²⁾ → 1 + ∑ sₖ⁴/(∑ sₖ²)²` as `x → 0`.

```lean
theorem PhyslibQuantumOptics.tendsto_g2_lowGain.{u_1} {κ : Type u_1} [Fintype κ] (s : κ → ℝ)
  (hs : ∑ k, s k ^ 2 ≠ 0) :
  Filter.Tendsto (fun x => 1 + (∑ k, Real.sinh (x * s k) ^ 4) / (∑ k, Real.sinh (x * s k) ^ 2) ^ 2)
    (nhdsWithin 0 {0}ᶜ) (nhds (1 + (∑ k, s k ^ 4) / (∑ k, s k ^ 2) ^ 2))
```

Hypotheses:

- `hs : ∑ k, s k ^ 2 ≠ 0`

### `PhyslibQuantumOptics.tendsto_g2_schmidt`

**`g⁽²⁾ → 1 + 1/K` at low gain**, when the gains are `x` times the Schmidt coefficients of the
pair state `ψ` and `K` is its effective Schmidt number.

```lean
theorem PhyslibQuantumOptics.tendsto_g2_schmidt.{u_2, u_3} {d₁ : Type u_2} {d₂ : Type u_3} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂))
  (D : PhyslibQuantumOptics.SchmidtDecomposition (PhyslibQuantumOptics.coeffMatrix ψ)) :
  Filter.Tendsto
    (fun x =>
      (∫ (ω : d₁ → ℕ),
          (∑ k, ↑(ω k)) *
            (∑ k, ↑(ω k) - 1) ∂PhyslibQuantumOptics.squeezedNumbers fun k => x * D.s k) /
        (∫ (ω : d₁ → ℕ), ∑ k, ↑(ω k) ∂PhyslibQuantumOptics.squeezedNumbers fun k => x * D.s k) ^ 2)
    (nhdsWithin 0 {0}ᶜ) (nhds (1 + 1 / PhyslibQuantumOptics.effectiveSchmidtNumber ψ))
```
