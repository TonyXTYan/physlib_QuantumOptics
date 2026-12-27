# Sampling-clock jitter with a reference on the nominal grid

Module `PhyslibQuantumOptics.FrequencyComb.TimingJitter`, source [`PhyslibQuantumOptics/FrequencyComb/TimingJitter.lean`](../../../PhyslibQuantumOptics/FrequencyComb/TimingJitter.lean).

A sampler reads the current at time `m Δ + δ m`. The digital mixer still
uses `m Δ`, starting from phase zero. Each tone therefore picks up a phase
error proportional to its own signed frequency. Mixing at the actual sample
time would give a different phase error.

* `jitteredRF_zero` recovers uniform sampling with additive errors.
* `jitteredRF_error_le` bounds the complex error for any finite signed spectrum.
* `jitteredDetector_error_le` uses the filtered, coherently summed coefficients
  of the f–2f current. A cancelled line contributes zero to the bound.
* `jitteredRF_const` gives the exact effect of a common delay.

Frequencies are in cycles per unit time. The record is nonempty for the
error estimates. Clock errors and additive sample errors may vary arbitrarily
within their bounds, including correlated errors and deterministic offsets.

### `PhyslibQuantumOptics.jitteredRF`

The digital reference runs at the nominal times. Only the current is
sampled at the displaced times, with additive error before mixing.

```lean
def PhyslibQuantumOptics.jitteredRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) : ℂ
```

Definition:

```lean
def jitteredRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.range N, (E (m * Δ + δ m) + e m) * tone (-f) (m * Δ)) / (N : ℂ)
```

### `PhyslibQuantumOptics.jitteredRF_zero`

Zero clock error leaves precisely the uniform readout.

```lean
theorem PhyslibQuantumOptics.jitteredRF_zero (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (e : ℕ → ℂ) :
  PhyslibQuantumOptics.jitteredRF N Δ f E 0 e = PhyslibQuantumOptics.sampledRF N Δ f E e
```

### `PhyslibQuantumOptics.jitteredRF_zero_budget`

A zero jitter budget need only hold on the recorded samples. The same
uniform additive error estimate then applies to an arbitrary current.

```lean
theorem PhyslibQuantumOptics.jitteredRF_zero_budget {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) {δ : ℕ → ℝ}
  {e : ℕ → ℂ} {ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ 0) (he : ∀ m < N, ‖e m‖ ≤ ε) :
  ‖PhyslibQuantumOptics.jitteredRF N Δ f E δ e - PhyslibQuantumOptics.sampledRF N Δ f E 0‖ ≤ ε
```

Hypotheses:

- `hN : 0 < N`
- `hδ : ∀ m < N, |δ m| ≤ 0`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.norm_tone_shift_le`

One tone moves by at most its angular frequency times the timing error.

```lean
theorem PhyslibQuantumOptics.norm_tone_shift_le (ν t d : ℝ) :
  ‖PhyslibQuantumOptics.tone ν (t + d) - PhyslibQuantumOptics.tone ν t‖ ≤ 2 * Real.pi * |ν| * |d|
```

### `PhyslibQuantumOptics.norm_rfSignal_shift_le`

For a finite spectrum the effect of a common time shift depends on
the first absolute frequency moment of the complex amplitudes.

```lean
theorem PhyslibQuantumOptics.norm_rfSignal_shift_le (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) {d J : ℝ}
  (hd : |d| ≤ J) :
  ‖PhyslibQuantumOptics.rfSignal S c (t + d) - PhyslibQuantumOptics.rfSignal S c t‖ ≤
    2 * Real.pi * J * ∑ ν ∈ S, |ν| * ‖c ν‖
```

Hypotheses:

- `hd : |d| ≤ J`

### `PhyslibQuantumOptics.jitteredRF_eq_sampledRF`

Sampling jitter acts as an extra additive error when the mixer uses
the nominal clock.

```lean
theorem PhyslibQuantumOptics.jitteredRF_eq_sampledRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
  PhyslibQuantumOptics.jitteredRF N Δ f E δ e =
    PhyslibQuantumOptics.sampledRF N Δ f E fun m => e m + (E (↑m * Δ + δ m) - E (↑m * Δ))
```

### `PhyslibQuantumOptics.jitteredRF_add_noise`

At fixed clock errors the change from additive sample noise is
exactly the nominal readout of the noise on its own.

```lean
theorem PhyslibQuantumOptics.jitteredRF_add_noise (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
  PhyslibQuantumOptics.jitteredRF N Δ f E δ e =
    PhyslibQuantumOptics.jitteredRF N Δ f E δ 0 + PhyslibQuantumOptics.sampledRF N Δ f 0 e
```

### `PhyslibQuantumOptics.jitteredRF_noise_le`

The additive bound still holds when both records share the same
timing errors, however large those errors are.

```lean
theorem PhyslibQuantumOptics.jitteredRF_noise_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) (δ : ℕ → ℝ)
  {e : ℕ → ℂ} {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
  ‖PhyslibQuantumOptics.jitteredRF N Δ f E δ e - PhyslibQuantumOptics.jitteredRF N Δ f E δ 0‖ ≤ ε
```

Hypotheses:

- `hN : 0 < N`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.jitteredRF_coherent_error`

A coherent error at the nominal reference frequency changes the readout
by its full complex amplitude even if the sampling times are irregular.

```lean
theorem PhyslibQuantumOptics.jitteredRF_coherent_error {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ)
  (δ : ℕ → ℝ) (z : ℂ) :
  (PhyslibQuantumOptics.jitteredRF N Δ f E δ fun m => z * PhyslibQuantumOptics.tone f (↑m * Δ)) =
    PhyslibQuantumOptics.jitteredRF N Δ f E δ 0 + z
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumOptics.jitteredRF_error_le`

The change from the noiseless uniform readout is at most the additive
error budget plus the time budget times a bound on the slope of the signal.

```lean
theorem PhyslibQuantumOptics.jitteredRF_error_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ)
  {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
  ‖PhyslibQuantumOptics.jitteredRF N Δ f (PhyslibQuantumOptics.rfSignal S c) δ e -
        PhyslibQuantumOptics.sampledRF N Δ f (PhyslibQuantumOptics.rfSignal S c) 0‖ ≤
    ε + 2 * Real.pi * J * ∑ ν ∈ S, |ν| * ‖c ν‖
```

Hypotheses:

- `hN : 0 < N`
- `hδ : ∀ m < N, |δ m| ≤ J`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.jitteredDetector_error_le`

For the filtered comb current the gain acts on the coherent coefficient
at each signed frequency. This estimate allows arbitrary steady-state gains.

```lean
theorem PhyslibQuantumOptics.jitteredDetector_error_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (H : ℝ → ℂ)
  (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ}
  (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
  have E := PhyslibQuantumOptics.filteredDetector H frep fceo s u a b;
  ‖PhyslibQuantumOptics.jitteredRF N Δ f E δ e - PhyslibQuantumOptics.sampledRF N Δ f E 0‖ ≤
    ε +
      2 * Real.pi * J *
        ∑ ν ∈ PhyslibQuantumOptics.detectorRFSet frep fceo s u,
          |ν| * ‖H ν * PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν‖
```

Hypotheses:

- `hN : 0 < N`
- `hδ : ∀ m < N, |δ m| ≤ J`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.jitteredRF_const`

A constant timing error rotates each spectral coefficient before
the usual Dirichlet response is applied.

```lean
theorem PhyslibQuantumOptics.jitteredRF_const (N : ℕ) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) (d : ℝ) :
  PhyslibQuantumOptics.jitteredRF N Δ f (PhyslibQuantumOptics.rfSignal S c) (fun x => d) 0 =
    ∑ ν ∈ S,
      c ν * PhyslibQuantumOptics.tone ν d * PhyslibQuantumOptics.sampleResponse N ((f - ν) * Δ)
```
