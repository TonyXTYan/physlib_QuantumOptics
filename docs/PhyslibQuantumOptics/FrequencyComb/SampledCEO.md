# A sampled f–2f detector and the loss of a quadrature at the Nyquist rate

Module `PhyslibQuantumOptics.FrequencyComb.SampledCEO`, source [`PhyslibQuantumOptics/FrequencyComb/SampledCEO.lean`](../../../PhyslibQuantumOptics/FrequencyComb/SampledCEO.lean).

With DC and the upper bands rejected, conjugate gains at opposite offsets
give a real pair of tones. Let `z` denote the gain times the coherent sum
over matching teeth. On sampling, the negative tone can coincide with the
positive one, even if the analogue filter passed exactly the desired pair.

* `sampledCEO_ne_zero_iff` detects any nonzero `z` without noise once two
  samples are available, provided the two tones do not alias.
* `sampledCEO_alias` gives twice the real part of `z` in the alias case.
* `sampledCEO_error_le` includes leakage and arbitrary bounded sample errors.
* `quadratureCurrent_noisy` separates two sample rates in a worked example
  even with errors up to 0.1 per sample. The offset is 20 MHz. Sampling
  at 40 million samples per second can miss the entire beat, while sampling
  at twice that rate recovers it with any positive even sample count.

The offset is strictly between zero and half the repetition rate. The two
finite combs share a spatial mode and polarisation. The square-law detector
and the RF filter are in steady state. The filter rejects DC and all
frequencies above half the repetition rate in magnitude. Sampling is
uniform from time zero with exact clock and reference. Noise enters as
an additive sample error. No stochastic or timing model is assumed.

### `PhyslibQuantumOptics.sampledCEO_eq`

The negative tone is weighted by the normalised Dirichlet response
at twice the CEO in cycles per sample.

```lean
theorem PhyslibQuantumOptics.sampledCEO_eq {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ)
  (a b : ℤ → ℂ) :
  have z := H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b;
  PhyslibQuantumOptics.sampledRF N Δ fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) 0 =
    z + (starRingEnd ℂ) z * PhyslibQuantumOptics.sampleResponse N (2 * fceo * Δ)
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`

### `PhyslibQuantumOptics.sampledCEO_ne_zero_iff`

With at least two samples and no alias between the two offset tones,
no nonzero signal disappears in the noiseless readout.

```lean
theorem PhyslibQuantumOptics.sampledCEO_ne_zero_iff {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 2 ≤ N) {Δ : ℝ}
  (hsep : ¬∃ k, 2 * fceo * Δ = ↑k) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.sampledRF N Δ fceo
        (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) 0 ≠
      0 ↔
    H fceo ≠ 0 ∧ PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b ≠ 0
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 2 ≤ N`
- `hsep : ¬∃ k, 2 * fceo * Δ = ↑k`

### `PhyslibQuantumOptics.sampledCEO_alias`

When the sampled offsets coincide, the imaginary part of the gained
coefficient is lost for every positive number of samples.

```lean
theorem PhyslibQuantumOptics.sampledCEO_alias {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) {Δ : ℝ}
  (halias : ∃ k, 2 * fceo * Δ = ↑k) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.sampledRF N Δ fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) 0 =
    ↑(2 * (H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b).re)
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `halias : ∃ k, 2 * fceo * Δ = ↑k`

### `PhyslibQuantumOptics.sampledCEO_exact`

When the difference between the two offset tones completes a whole
number of cycles over the record without aliasing, recovery is exact.

```lean
theorem PhyslibQuantumOptics.sampledCEO_exact {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) {Δ : ℝ}
  (hsep : ¬∃ k, 2 * fceo * Δ = ↑k) (hgrid : ∃ k, ↑N * (2 * fceo * Δ) = ↑k) (s u : Finset ℤ)
  (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.sampledRF N Δ fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) 0 =
    H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `hsep : ¬∃ k, 2 * fceo * Δ = ↑k`
- `hgrid : ∃ k, ↑N * (2 * fceo * Δ) = ↑k`

### `PhyslibQuantumOptics.sampledCEO_error_le`

Worst-case readout error from arbitrary bounded sample noise and
leakage of the reflected line. No averaging benefit is assumed for noise.

```lean
theorem PhyslibQuantumOptics.sampledCEO_error_le {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
  {e : ℕ → ℂ} {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
  have z := H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b;
  ‖PhyslibQuantumOptics.sampledRF N Δ fceo
          (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) e -
        z‖ ≤
    ε + ‖z‖ * ‖PhyslibQuantumOptics.sampleResponse N (2 * fceo * Δ)‖
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.sampledCEO_gt`

The remaining margin after reflected-tone leakage suffices to exceed
a threshold `τ` even with errors up to `ε` per sample.

```lean
theorem PhyslibQuantumOptics.sampledCEO_gt {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
  {e : ℕ → ℂ} {ε τ : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε)
  (hmargin :
    τ + ε <
      ‖H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b‖ *
        (1 - ‖PhyslibQuantumOptics.sampleResponse N (2 * fceo * Δ)‖)) :
  τ <
    ‖PhyslibQuantumOptics.sampledRF N Δ fceo
        (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) e‖
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `he : ∀ m < N, ‖e m‖ ≤ ε`
- `hmargin : τ + ε < ‖H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b‖ * (1 - ‖PhyslibQuantumOptics.sampleResponse N (2 * fceo * Δ)‖)`

### `PhyslibQuantumOptics.two_tooth_quadrature`

The two matched teeth contribute in phase quadrature with respect to
the reference. The true coefficient has magnitude two.

```lean
theorem PhyslibQuantumOptics.two_tooth_quadrature :
  PhyslibQuantumOptics.detectorRFCoeff 100 20 {0, 1} {0, 1} (fun x => 1) (fun x => Complex.I) 20 =
    2 * Complex.I
```

### `PhyslibQuantumOptics.quadratureCurrent`

The two-tooth quadrature example with a 1–50 MHz passband. Frequencies
are in MHz and time in microseconds, so 1/40 is 25 ns.

```lean
def PhyslibQuantumOptics.quadratureCurrent : ℝ → ℂ
```

Definition:

```lean
def quadratureCurrent : ℝ → ℂ :=
  filteredDetector (rfBand 1 50) 100 20 {0, 1} {0, 1} (fun _ => 1) (fun _ => I)
```

### `PhyslibQuantumOptics.quadratureCurrent_alias`

At 40 million samples per second the two signs of 20 MHz alias. A
nonzero beat in quadrature disappears for every nonempty record.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_alias {N : ℕ} (hN : 0 < N) :
  PhyslibQuantumOptics.sampledRF N (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent 0 = 0
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumOptics.quadratureCurrent_recovered`

At 80 million samples per second every positive even sample count
recovers the complex beat exactly.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_recovered {N : ℕ} (hN : 0 < N) :
  PhyslibQuantumOptics.sampledRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent 0 =
    2 * Complex.I
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumOptics.quadratureCurrent_noisy`

With errors up to 0.1 in the same units as the current, the two
readout magnitudes are separated by at least 1.8 for any positive even
number of samples. The errors at the two rates may differ.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_noisy {N : ℕ} (hN : 0 < N) {e₁ e₂ : ℕ → ℂ}
  (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
  ‖PhyslibQuantumOptics.sampledRF (2 * N) (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent e₁‖ ≤
      1 / 10 ∧
    19 / 10 ≤
        ‖PhyslibQuantumOptics.sampledRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent
            e₂‖ ∧
      ‖PhyslibQuantumOptics.sampledRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent
            e₂‖ ≤
        21 / 10
```

Hypotheses:

- `hN : 0 < N`
- `he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10`
- `he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10`
