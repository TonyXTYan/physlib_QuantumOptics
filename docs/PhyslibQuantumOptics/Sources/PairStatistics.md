# Multi-pair emission: pair statistics of spontaneous parametric sources

Module `PhyslibQuantumOptics.Sources.PairStatistics`, source [`PhyslibQuantumOptics/Sources/PairStatistics.lean`](../../../PhyslibQuantumOptics/Sources/PairStatistics.lean).

## Model (assumptions, all explicit)

* **Single Schmidt mode.** The source emits the two-mode squeezed vacuum
  `√(1 - q) ∑ₙ q^{n/2} |n⟩|n⟩`, `q = tanh² r ∈ [0, 1)`. The number of pairs `n` then has the
  thermal (geometric) distribution `pairProb q n = (1 - q) qⁿ`; this file starts from the
  distribution, and `SqueezedVacuum.lean` derives it from the squeezing Hamiltonian.
* **Threshold herald.** A heralding detector of efficiency `η` clicks on `n` idler photons with
  probability `1 - (1 - η)ⁿ` (each photon is lost independently with probability `1 - η`, as in
  `DetectorEfficiency.lean`).
* **Many Schmidt modes.** The photon numbers `n_k` of the Schmidt modes are pairwise independent
  random variables in `L²`, each thermal in the sense `E[n_k(n_k - 1)] = 2 E[n_k]²`. At low gain
  the mean photon numbers are proportional to the Schmidt weights, `E[n_k] = c s_k²` (hypothesis
  of `g2_schmidt`). `MultimodeSqueezing.lean` derives these hypotheses for a product of two-mode
  squeezed vacua.

## Results

* `hasSum_pairProb`, `hasSum_mean_pairProb`, `hasSum_factorial_pairProb` : normalisation, mean
  `μ = q/(1 - q)`, second factorial moment `2μ²`; `g2_thermal` : `g⁽²⁾ = 2`.
* `hasSum_pairProb_ge_one`, `hasSum_pairProb_ge_two` : `P(n ≥ 1) = q`, `P(n ≥ 2) = q²`, so a
  fraction `q` of the emission events with any pair have more than one (`multiPairFraction`).
* `hasSum_heralded`, `heralded_mean`, `g2_heralded` : with an ideal herald, the heralded signal has
  `P(m) = (1 - q) q^{m-1}`, mean `1/(1 - q)` and `g⁽²⁾_h = 2q`: low gain gives single photons.
* `heraldProb_eq` : herald efficiency `η` clicks with probability `ηq / (1 - (1 - η)q)`.
* `multiPairFraction_eff`, `multiPairFraction_eff_ge` : given a click, the probability of more
  than one pair is `q (2 - η - (1 - η) q) ≥ q`: an inefficient herald raises multi-pair
  contamination, up to `≈ 2q`.
* `factorialMoment_sum_indep` : independent thermal modes, `N = ∑ n_k`:
  `E[N(N - 1)] = (∑ μ_k)² + ∑ μ_k²`, so `g2_sum_indep` : `g⁽²⁾ = 1 + ∑ μ_k² / (∑ μ_k)²`.
* `g2_schmidt` : with `μ_k = c s_k²` (low gain), the unheralded `g⁽²⁾` of one arm is
  `1 + 1/K`, `K` the effective Schmidt number of the pair state (`SchmidtNumber.lean`).

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.pairProb`

Thermal pair-number distribution `(1 - q) qⁿ` of a two-mode squeezed vacuum.

```lean
def PhyslibQuantumOptics.pairProb (q : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def pairProb (q : ℝ) (n : ℕ) : ℝ := (1 - q) * q ^ n
```

### `PhyslibQuantumOptics.hasSum_pairProb`

```lean
theorem PhyslibQuantumOptics.hasSum_pairProb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (PhyslibQuantumOptics.pairProb q) 1
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.hasSum_mean_pairProb`

Mean pair number `μ = q / (1 - q)`.

```lean
theorem PhyslibQuantumOptics.hasSum_mean_pairProb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => ↑n * PhyslibQuantumOptics.pairProb q n) (q / (1 - q))
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.hasSum_factorial_pairProb`

Second factorial moment `E[n(n - 1)] = 2 μ²`.

```lean
theorem PhyslibQuantumOptics.hasSum_factorial_pairProb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => ↑n * (↑n - 1) * PhyslibQuantumOptics.pairProb q n) (2 * (q / (1 - q)) ^ 2)
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.g2_thermal`

**Thermal statistics**: `g⁽²⁾(0) = E[n(n - 1)] / E[n]² = 2` for every `q ∈ (0, 1)`.

```lean
theorem PhyslibQuantumOptics.g2_thermal {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
  (∑' (n : ℕ), ↑n * (↑n - 1) * PhyslibQuantumOptics.pairProb q n) /
      (∑' (n : ℕ), ↑n * PhyslibQuantumOptics.pairProb q n) ^ 2 =
    2
```

Hypotheses:

- `h0 : 0 < q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.hasSum_pairProb_ge_one`

`P(n ≥ 1) = q`.

```lean
theorem PhyslibQuantumOptics.hasSum_pairProb_ge_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => PhyslibQuantumOptics.pairProb q (n + 1)) q
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.hasSum_pairProb_ge_two`

`P(n ≥ 2) = q²`.

```lean
theorem PhyslibQuantumOptics.hasSum_pairProb_ge_two {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => PhyslibQuantumOptics.pairProb q (n + 2)) (q ^ 2)
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.multiPairFraction`

**Multi-pair fraction**: among emission events with at least one pair, a fraction `q` have
two or more.

```lean
theorem PhyslibQuantumOptics.multiPairFraction {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
  (∑' (n : ℕ), PhyslibQuantumOptics.pairProb q (n + 2)) /
      ∑' (n : ℕ), PhyslibQuantumOptics.pairProb q (n + 1) =
    q
```

Hypotheses:

- `h0 : 0 < q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.hasSum_heralded`

Ideal herald (clicks iff `n ≥ 1`): the heralded signal has `m = n + 1` photons with
probability `pairProb q (m - 1)`, i.e. `(1 - q) qⁿ` for `m = n + 1`.

```lean
theorem PhyslibQuantumOptics.hasSum_heralded {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
  HasSum (fun n => PhyslibQuantumOptics.pairProb q (n + 1) / q) 1
```

Hypotheses:

- `h0 : 0 < q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.heralded_mean`

Heralded mean photon number `1 / (1 - q)`.

```lean
theorem PhyslibQuantumOptics.heralded_mean {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => (↑n + 1) * PhyslibQuantumOptics.pairProb q n) (1 / (1 - q))
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.heralded_factorial`

Heralded second factorial moment `E[m(m - 1)] = 2q / (1 - q)²`.

```lean
theorem PhyslibQuantumOptics.heralded_factorial {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => (↑n + 1) * ↑n * PhyslibQuantumOptics.pairProb q n) (2 * q / (1 - q) ^ 2)
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.g2_heralded`

**Heralded `g⁽²⁾_h = 2q`**: an ideally heralded photon from a single-mode source approaches a
single photon (`g⁽²⁾ → 0`) as `q → 0`.

```lean
theorem PhyslibQuantumOptics.g2_heralded {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
  (∑' (n : ℕ), (↑n + 1) * ↑n * PhyslibQuantumOptics.pairProb q n) /
      (∑' (n : ℕ), (↑n + 1) * PhyslibQuantumOptics.pairProb q n) ^ 2 =
    2 * q
```

Hypotheses:

- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.thresholdClick`

Click probability of a threshold detector of efficiency `η` on `n` photons.

```lean
def PhyslibQuantumOptics.thresholdClick (η : ℝ) (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def thresholdClick (η : ℝ) (n : ℕ) : ℝ := 1 - (1 - η) ^ n
```

### `PhyslibQuantumOptics.heraldProb_eq`

**Herald probability** with efficiency `η`: `∑ₙ P(n)(1 - (1 - η)ⁿ) = ηq / (1 - (1 - η)q)`.

```lean
theorem PhyslibQuantumOptics.heraldProb_eq {q η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h0 : 0 ≤ q) (h1 : q < 1) :
  HasSum (fun n => PhyslibQuantumOptics.pairProb q n * PhyslibQuantumOptics.thresholdClick η n)
    (η * q / (1 - (1 - η) * q))
```

Hypotheses:

- `hη0 : 0 ≤ η`
- `hη1 : η ≤ 1`
- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.multiPairFraction_eff`

**Multi-pair fraction given a herald click** (efficiency `η > 0`): the probability that more
than one pair was emitted is `q (2 - η - (1 - η) q)`. Here `P(click, n = 1) = (1 - q) q η`.

```lean
theorem PhyslibQuantumOptics.multiPairFraction_eff {q η : ℝ} (hη0 : 0 < η) (h0 : 0 < q) (h1 : q < 1) :
  1 -
      PhyslibQuantumOptics.pairProb q 1 * PhyslibQuantumOptics.thresholdClick η 1 /
        (η * q / (1 - (1 - η) * q)) =
    q * (2 - η - (1 - η) * q)
```

Hypotheses:

- `hη0 : 0 < η`
- `h0 : 0 < q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.multiPairFraction_eff_ge`

An inefficient herald never lowers the multi-pair fraction below the ideal `q`.

```lean
theorem PhyslibQuantumOptics.multiPairFraction_eff_ge {q η : ℝ} (hη1 : η ≤ 1) (h0 : 0 ≤ q) (h1 : q < 1) :
  q ≤ q * (2 - η - (1 - η) * q)
```

Hypotheses:

- `hη1 : η ≤ 1`
- `h0 : 0 ≤ q`
- `h1 : q < 1`

### `PhyslibQuantumOptics.factorialMoment_sum_indep`

**Factorial moment of independent thermal modes.** If the mode photon numbers `n_k` are
pairwise independent, in `L²`, and thermal (`E[n_k(n_k - 1)] = 2 E[n_k]²`), then the total
`N = ∑ n_k` has `E[N(N - 1)] = (∑ μ_k)² + ∑ μ_k²`.

```lean
theorem PhyslibQuantumOptics.factorialMoment_sum_indep.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {κ : Type u_2} [Fintype κ]
  [DecidableEq κ] (n : κ → Ω → ℝ) (hL2 : ∀ (k : κ), MeasureTheory.MemLp (n k) 2 P)
  (hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P)
  (hth : ∀ (k : κ), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2) :
  ∫ (ω : Ω), (∑ k, n k ω) * (∑ k, n k ω - 1) ∂P =
    (∑ k, ∫ (ω : Ω), n k ω ∂P) ^ 2 + ∑ k, (∫ (ω : Ω), n k ω ∂P) ^ 2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hL2 : ∀ (k : κ), MeasureTheory.MemLp (n k) 2 P`
- `hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P`
- `hth : ∀ (k : κ), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2`

### `PhyslibQuantumOptics.g2_sum_indep`

**`g⁽²⁾` of a sum of independent thermal modes**: `1 + ∑ μ_k² / (∑ μ_k)²`.

```lean
theorem PhyslibQuantumOptics.g2_sum_indep.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {κ : Type u_2} [Fintype κ]
  [DecidableEq κ] (n : κ → Ω → ℝ) (hL2 : ∀ (k : κ), MeasureTheory.MemLp (n k) 2 P)
  (hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P)
  (hth : ∀ (k : κ), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2)
  (hμ : ∫ (ω : Ω), ∑ k, n k ω ∂P ≠ 0) :
  (∫ (ω : Ω), (∑ k, n k ω) * (∑ k, n k ω - 1) ∂P) / (∫ (ω : Ω), ∑ k, n k ω ∂P) ^ 2 =
    1 + (∑ k, (∫ (ω : Ω), n k ω ∂P) ^ 2) / (∑ k, ∫ (ω : Ω), n k ω ∂P) ^ 2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hL2 : ∀ (k : κ), MeasureTheory.MemLp (n k) 2 P`
- `hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P`
- `hth : ∀ (k : κ), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2`
- `hμ : ∫ (ω : Ω), ∑ k, n k ω ∂P ≠ 0`

### `PhyslibQuantumOptics.g2_schmidt`

**Unheralded `g⁽²⁾ = 1 + 1/K`.** Independent thermal Schmidt modes whose mean photon numbers
are proportional to the Schmidt weights (`E[n_k] = c s_k²`, `c > 0`; the low-gain regime) give one
arm of the source `g⁽²⁾ = 1 + 1/K`, `K` the effective Schmidt number of the pair state `ψ`.

```lean
theorem PhyslibQuantumOptics.g2_schmidt.{u_1, u_3, u_4} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {d₁ : Type u_3}
  {d₂ : Type u_4} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂))
  (D : PhyslibQuantumOptics.SchmidtDecomposition (PhyslibQuantumOptics.coeffMatrix ψ))
  (n : d₁ → Ω → ℝ) (hL2 : ∀ (k : d₁), MeasureTheory.MemLp (n k) 2 P)
  (hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P)
  (hth : ∀ (k : d₁), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2) (c : ℝ)
  (hc : 0 < c) (hμ : ∀ (k : d₁), ∫ (ω : Ω), n k ω ∂P = c * D.s k ^ 2) :
  (∫ (ω : Ω), (∑ k, n k ω) * (∑ k, n k ω - 1) ∂P) / (∫ (ω : Ω), ∑ k, n k ω ∂P) ^ 2 =
    1 + 1 / PhyslibQuantumOptics.effectiveSchmidtNumber ψ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hL2 : ∀ (k : d₁), MeasureTheory.MemLp (n k) 2 P`
- `hind : Pairwise fun j k => ProbabilityTheory.IndepFun (n j) (n k) P`
- `hth : ∀ (k : d₁), ∫ (ω : Ω), n k ω * (n k ω - 1) ∂P = 2 * (∫ (ω : Ω), n k ω ∂P) ^ 2`
- `hc : 0 < c`
- `hμ : ∀ (k : d₁), ∫ (ω : Ω), n k ω ∂P = c * D.s k ^ 2`
