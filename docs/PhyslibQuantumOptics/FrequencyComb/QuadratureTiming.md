# Sharp timing margins for a beat in quadrature

Module `PhyslibQuantumOptics.FrequencyComb.QuadratureTiming`, source [`PhyslibQuantumOptics/FrequencyComb/QuadratureTiming.lean`](../../../PhyslibQuantumOptics/FrequencyComb/QuadratureTiming.lean).

At 40 million samples per second every nominal sample lands on a zero of
the 20 MHz quadrature current. At 80 million samples per second the odd
samples land on extrema. Their contribution in the imaginary direction
changes only to second order in the timing error.

* `quadratureCurrent_slow_le` and `quadratureCurrent_fast_ge` bound the two
  magnitudes using sine and cosine of the largest phase error.
* `quadratureCurrent_slow_attains` and `quadratureCurrent_fast_attains` give
  records attaining those bounds with coherent additive errors.
* `quadratureCurrent_threshold_iff` characterises the exact interval of
  strict separating thresholds.
* `quadratureCurrent_threshold` certifies a range of thresholds at 1 ns jitter.

The clock and optical conventions are those of `JitteredCEO`. The nominal
grid begins at time zero. Timing errors can vary between samples and are
given in microseconds. The sharp bounds cover up to a quarter of a beat
period. The fast record has an even number of samples.

### `PhyslibQuantumOptics.quadratureCurrent_fast_eq`

At 80 million samples per second each successive pair of clock ticks
gives one real contribution and one imaginary contribution.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_fast_eq (N : ℕ) (δ : ℕ → ℝ) :
  PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent δ 0 =
    (∑ m ∈ Finset.range N,
        (↑(-4 * Real.sin (2 * Real.pi * 20 * δ (2 * m))) +
          ↑(4 * Real.cos (2 * Real.pi * 20 * δ (2 * m + 1))) * Complex.I)) /
      ↑(2 * N)
```

### `PhyslibQuantumOptics.quadratureCurrent_slow_le`

At the slower clock the phase error can put every readout sample
on the same side of the zero. The timing allowance is at most 12.5 ns.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_slow_le {N : ℕ} (hN : 0 < N) {δ : ℕ → ℝ} {e : ℕ → ℂ}
  {J ε : ℝ} (hJ : J ≤ 1 / 80) (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
  ‖PhyslibQuantumOptics.jitteredRF N (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent δ e‖ ≤
    4 * Real.sin (2 * Real.pi * 20 * J) + ε
```

Hypotheses:

- `hN : 0 < N`
- `hJ : J ≤ 1 / 80`
- `hδ : ∀ m < N, |δ m| ≤ J`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.quadratureCurrent_fast_ge`

At the faster clock the odd ticks alone guarantee this magnitude.
The jitter on the even ticks need not be bounded.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_fast_ge {N : ℕ} (hN : 0 < N) {δ : ℕ → ℝ} {e : ℕ → ℂ}
  {J ε : ℝ} (hJ : J ≤ 1 / 80) (hδ : ∀ m < N, |δ (2 * m + 1)| ≤ J) (he : ∀ m < 2 * N, ‖e m‖ ≤ ε) :
  2 * Real.cos (2 * Real.pi * 20 * J) - ε ≤
    ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent δ e‖
```

Hypotheses:

- `hN : 0 < N`
- `hJ : J ≤ 1 / 80`
- `hδ : ∀ m < N, |δ (2 * m + 1)| ≤ J`
- `he : ∀ m < 2 * N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.quadratureCurrent_slow_attains`

A common delay and a coherent negative error attain the slower
clock's upper bound.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_slow_attains {N : ℕ} (hN : 0 < N) {J ε : ℝ} (hJ₀ : 0 ≤ J)
  (hJ : J ≤ 1 / 80) (hε : 0 ≤ ε) :
  ∃ δ e,
    (∀ (m : ℕ), |δ m| ≤ J) ∧
      (∀ (m : ℕ), ‖e m‖ ≤ ε) ∧
        ‖PhyslibQuantumOptics.jitteredRF N (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent δ e‖ =
          4 * Real.sin (2 * Real.pi * 20 * J) + ε
```

Hypotheses:

- `hN : 0 < N`
- `hJ₀ : 0 ≤ J`
- `hJ : J ≤ 1 / 80`
- `hε : 0 ≤ ε`

### `PhyslibQuantumOptics.quadratureCurrent_fast_attains`

Delay just the odd ticks and choose the coherent error opposite
to the imaginary readout. This attains the faster clock's lower bound
whenever the bound is nonnegative.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_fast_attains {N : ℕ} (hN : 0 < N) {J ε : ℝ} (hJ₀ : 0 ≤ J)
  (hε : 0 ≤ ε) (hpos : ε ≤ 2 * Real.cos (2 * Real.pi * 20 * J)) :
  ∃ δ e,
    (∀ (m : ℕ), |δ m| ≤ J) ∧
      (∀ (m : ℕ), ‖e m‖ ≤ ε) ∧
        ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent
              δ e‖ =
          2 * Real.cos (2 * Real.pi * 20 * J) - ε
```

Hypotheses:

- `hN : 0 < N`
- `hJ₀ : 0 ≤ J`
- `hε : 0 ≤ ε`
- `hpos : ε ≤ 2 * Real.cos (2 * Real.pi * 20 * J)`

### `PhyslibQuantumOptics.quadratureCurrent_threshold_iff`

Exact criterion for strict separation by a fixed threshold. The errors
at the two rates need not be the same. The additive budget is assumed
small enough that the lower magnitude bound is nonnegative.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_threshold_iff {N : ℕ} (hN : 0 < N) {J ε : ℝ} (τ : ℝ)
  (hJ₀ : 0 ≤ J) (hJ : J ≤ 1 / 80) (hε : 0 ≤ ε) (hpos : ε ≤ 2 * Real.cos (2 * Real.pi * 20 * J)) :
  (∀ (δ₁ δ₂ : ℕ → ℝ) (e₁ e₂ : ℕ → ℂ),
      (∀ m < 2 * N, |δ₁ m| ≤ J) →
        (∀ m < 2 * N, |δ₂ m| ≤ J) →
          (∀ m < 2 * N, ‖e₁ m‖ ≤ ε) →
            (∀ m < 2 * N, ‖e₂ m‖ ≤ ε) →
              ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 40) 20
                      PhyslibQuantumOptics.quadratureCurrent δ₁ e₁‖ <
                  τ ∧
                τ <
                  ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20
                      PhyslibQuantumOptics.quadratureCurrent δ₂ e₂‖) ↔
    4 * Real.sin (2 * Real.pi * 20 * J) + ε < τ ∧ τ < 2 * Real.cos (2 * Real.pi * 20 * J) - ε
```

Hypotheses:

- `hN : 0 < N`
- `hJ₀ : 0 ≤ J`
- `hJ : J ≤ 1 / 80`
- `hε : 0 ≤ ε`
- `hpos : ε ≤ 2 * Real.cos (2 * Real.pi * 20 * J)`

### `PhyslibQuantumOptics.quadratureCurrent_threshold`

Every threshold from 0.61 to 1.88, including one, separates the two
sample rates under the stated 1 ns and 0.1 bounds. At the fast rate only
the odd ticks need timing control.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_threshold {N : ℕ} (hN : 0 < N) {τ : ℝ}
  (hτ : τ ∈ Set.Icc 0.61 1.88) {δ₁ δ₂ : ℕ → ℝ} {e₁ e₂ : ℕ → ℂ}
  (hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000) (hδ₂ : ∀ m < N, |δ₂ (2 * m + 1)| ≤ 1 / 1000)
  (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
  ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent δ₁
          e₁‖ <
      τ ∧
    τ <
      ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent δ₂
          e₂‖
```

Hypotheses:

- `hN : 0 < N`
- `hτ : τ ∈ Set.Icc 0.61 1.88`
- `hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000`
- `hδ₂ : ∀ m < N, |δ₂ (2 * m + 1)| ≤ 1 / 1000`
- `he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10`
- `he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10`
