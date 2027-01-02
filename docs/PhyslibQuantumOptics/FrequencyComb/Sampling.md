# Uniform sampling of signed RF lines

Module `PhyslibQuantumOptics.FrequencyComb.Sampling`, source [`PhyslibQuantumOptics/FrequencyComb/Sampling.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Sampling.lean).

A complex readout averages the samples after mixing with the conjugate
reference. Other lines contribute through the normalised Dirichlet
kernel. At integer cycles per sample the kernel is one, however many
samples we take. For two or more samples its magnitude is strictly less
than one at every other frequency difference.

* `sampledRF_eq_sum` computes the noiseless readout for any finite spectrum.
* `sampledRF_eq_alias_sum` groups exactly the indistinguishable lines
  when the differences complete whole cycles over the record.
* `sampledRF_noise_le` bounds the error from arbitrary bounded sample noise.

The first sample is at time zero. Take a positive sample interval `Δ` and
a positive sample count `N`. Some identities also hold for zero or negative
spacing. The error may be complex and correlated from sample to sample.

### `PhyslibQuantumOptics.sampledRF`

Mix with frequency `f` and average `N` consecutive samples of `E` taken
at spacing `Δ`. The additive error `e m` enters before mixing.

```lean
def PhyslibQuantumOptics.sampledRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (e : ℕ → ℂ) : ℂ
```

Definition:

```lean
def sampledRF (N : ℕ) (Δ f : ℝ) (E : ℝ → ℂ) (e : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.range N, (E (m * Δ) + e m) * tone (-f) (m * Δ)) / (N : ℂ)
```

### `PhyslibQuantumOptics.sampleResponse`

Normalised Dirichlet response at `x` cycles per sample, with sign
convention `x = (reference frequency − signal frequency) * Δ`.

```lean
def PhyslibQuantumOptics.sampleResponse (N : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
def sampleResponse (N : ℕ) (x : ℝ) : ℂ := dirichlet N x / N
```

### `PhyslibQuantumOptics.sampleResponse_int`

An exact alias has unit response for every nonempty record.

```lean
theorem PhyslibQuantumOptics.sampleResponse_int {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : ∃ k, x = ↑k) :
  PhyslibQuantumOptics.sampleResponse N x = 1
```

Hypotheses:

- `hN : 0 < N`
- `hx : ∃ k, x = ↑k`

### `PhyslibQuantumOptics.sampleResponse_zero`

On the frequency grid of the record all non-alias contributions vanish.

```lean
theorem PhyslibQuantumOptics.sampleResponse_zero {N : ℕ} {x : ℝ} (hx : ¬∃ k, x = ↑k)
  (hgrid : ∃ k, ↑N * x = ↑k) : PhyslibQuantumOptics.sampleResponse N x = 0
```

Hypotheses:

- `hx : ¬∃ k, x = ↑k`
- `hgrid : ∃ k, ↑N * x = ↑k`

### `PhyslibQuantumOptics.norm_sampleResponse_lt_one`

At a non-integer frequency difference in cycles per sample, the first
two phasors already fail to add in phase. Later samples cannot restore unit
response. This does not require a whole number of cycles in the record.

```lean
theorem PhyslibQuantumOptics.norm_sampleResponse_lt_one {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : ¬∃ k, x = ↑k) :
  ‖PhyslibQuantumOptics.sampleResponse N x‖ < 1
```

Hypotheses:

- `hN : 2 ≤ N`
- `hx : ¬∃ k, x = ↑k`

### `PhyslibQuantumOptics.sampledRF_eq_sum`

Each signed line contributes its amplitude times the response at its
frequency separation from the reference, in cycles per sample.

```lean
theorem PhyslibQuantumOptics.sampledRF_eq_sum (N : ℕ) (Δ f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) :
  PhyslibQuantumOptics.sampledRF N Δ f (PhyslibQuantumOptics.rfSignal S c) 0 =
    ∑ ν ∈ S, c ν * PhyslibQuantumOptics.sampleResponse N ((f - ν) * Δ)
```

### `PhyslibQuantumOptics.rfAliases`

Lines whose difference from the reference is an integer multiple of
the sample rate. Both signs matter even for a real signal.

```lean
def PhyslibQuantumOptics.rfAliases (S : Finset ℝ) (Δ f : ℝ) : Finset ℝ
```

Definition:

```lean
def rfAliases (S : Finset ℝ) (Δ f : ℝ) : Finset ℝ := by
  classical
  exact S.filter fun ν => ∃ k : ℤ, (f - ν) * Δ = k
```

### `PhyslibQuantumOptics.sampledRF_eq_alias_sum`

When every difference completes a whole number of cycles in `N Δ`,
the readout is exactly the coherent sum over the aliases of the reference.

```lean
theorem PhyslibQuantumOptics.sampledRF_eq_alias_sum {N : ℕ} (hN : 0 < N) {Δ f : ℝ} {S : Finset ℝ}
  (hgrid : ∀ ν ∈ S, ∃ k, ↑N * ((f - ν) * Δ) = ↑k) (c : ℝ → ℂ) :
  PhyslibQuantumOptics.sampledRF N Δ f (PhyslibQuantumOptics.rfSignal S c) 0 =
    ∑ ν ∈ PhyslibQuantumOptics.rfAliases S Δ f, c ν
```

Hypotheses:

- `hN : 0 < N`
- `hgrid : ∀ ν ∈ S, ∃ k, ↑N * ((f - ν) * Δ) = ↑k`

### `PhyslibQuantumOptics.sampledRF_noise_le`

A per-sample error of at most `ε` changes the complex readout by at
most `ε`. This bound requires no independence or zero-mean assumption.

```lean
theorem PhyslibQuantumOptics.sampledRF_noise_le {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) {e : ℕ → ℂ}
  {ε : ℝ} (he : ∀ m < N, ‖e m‖ ≤ ε) :
  ‖PhyslibQuantumOptics.sampledRF N Δ f E e - PhyslibQuantumOptics.sampledRF N Δ f E 0‖ ≤ ε
```

Hypotheses:

- `hN : 0 < N`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.sampledRF_coherent_error`

A coherent error at the reference frequency survives averaging
unchanged. Its magnitude at every sample is `‖z‖`, so the noise bound
is sharp for complex additive errors.

```lean
theorem PhyslibQuantumOptics.sampledRF_coherent_error {N : ℕ} (hN : 0 < N) (Δ f : ℝ) (E : ℝ → ℂ) (z : ℂ) :
  (PhyslibQuantumOptics.sampledRF N Δ f E fun m => z * PhyslibQuantumOptics.tone f (↑m * Δ)) =
    PhyslibQuantumOptics.sampledRF N Δ f E 0 + z
```

Hypotheses:

- `hN : 0 < N`
