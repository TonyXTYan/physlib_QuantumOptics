# Reading a carrier-envelope offset with bounded clock jitter

Module `PhyslibQuantumOptics.FrequencyComb.JitteredCEO`, source [`PhyslibQuantumOptics/FrequencyComb/JitteredCEO.lean`](../../../PhyslibQuantumOptics/FrequencyComb/JitteredCEO.lean).

The two signed offset tones contribute equally to the timing error budget.
This budget depends on the coherent beat amplitude after filtering. It
vanishes if the matching teeth cancel.

* `jitteredCEO_error_le` compares the jittered complex readout with the
  noiseless uniform one, including arbitrary bounded additive errors.
* `jitteredCEO_cancel` shows that arbitrary timing errors cannot restore a
  beat cancelled in the filtered current.
* `jitteredCEO_alias` gives the exact effect of a constant delay when the
  two signs of the offset alias.
* `quadratureCurrent_delay_ne_zero` shows that even 1 ns of delay can undo
  exact cancellation at 40 million samples per second.
* `quadratureCurrent_jitter` separates 40 and 80 million samples per second
  with a threshold of one, allowing 1 ns of jitter and 0.1 of additive error.

As in `SampledCEO`, the two finite combs share a mode and polarisation.
The steady-state square-law detector rejects DC and frequencies above half
the repetition rate in magnitude. Gains at the two offsets are conjugate.
The nominal clock starts at zero. Only the current sees the timing errors.
The example uses frequencies in MHz and time in microseconds.

### `PhyslibQuantumOptics.filteredDetector_eq_offsetPair`

With DC and the upper bands removed, the entire current is the sum of
the two conjugate offset tones. Either both vanish or both are present.

```lean
theorem PhyslibQuantumOptics.filteredDetector_eq_offsetPair {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  have z := H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b;
  PhyslibQuantumOptics.filteredDetector H frep fceo s u a b =
    PhyslibQuantumOptics.rfSignal {fceo, -fceo} fun ν => if ν = fceo then z else (starRingEnd ℂ) z
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`

### `PhyslibQuantumOptics.jitteredCEO_error_le`

The timing contribution is at most twice the angular frequency of
the offset times the timing budget and the magnitude of its coefficient.

```lean
theorem PhyslibQuantumOptics.jitteredCEO_error_le {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
  {δ : ℕ → ℝ} {e : ℕ → ℂ} {J ε : ℝ} (hδ : ∀ m < N, |δ m| ≤ J) (he : ∀ m < N, ‖e m‖ ≤ ε) :
  have E := PhyslibQuantumOptics.filteredDetector H frep fceo s u a b;
  ‖PhyslibQuantumOptics.jitteredRF N Δ fceo E δ e - PhyslibQuantumOptics.sampledRF N Δ fceo E 0‖ ≤
    ε + 4 * Real.pi * J * fceo * ‖H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b‖
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `hδ : ∀ m < N, |δ m| ≤ J`
- `he : ∀ m < N, ‖e m‖ ≤ ε`

### `PhyslibQuantumOptics.jitteredCEO_cancel`

A vanishing filtered coefficient leaves just the additive error readout.
This holds for arbitrary time errors, even beyond the small-jitter regime.

```lean
theorem PhyslibQuantumOptics.jitteredCEO_cancel {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (N : ℕ) (Δ : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ)
  (hcancel : H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b = 0) (δ : ℕ → ℝ) (e : ℕ → ℂ) :
  PhyslibQuantumOptics.jitteredRF N Δ fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) δ e =
    PhyslibQuantumOptics.sampledRF N Δ fceo 0 e
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hcancel : H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b = 0`

### `PhyslibQuantumOptics.jitteredCEO_alias`

A common sample delay rotates the coefficient before aliasing. Only
the real part of the rotated coefficient survives, doubled.

```lean
theorem PhyslibQuantumOptics.jitteredCEO_alias {N : ℕ} {frep fceo : ℝ} {H : ℝ → ℂ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (hzero : H 0 = 0)
  (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (hN : 0 < N) {Δ : ℝ}
  (halias : ∃ k, 2 * fceo * Δ = ↑k) (s u : Finset ℤ) (a b : ℤ → ℂ) (d : ℝ) :
  have z := H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b;
  PhyslibQuantumOptics.jitteredRF N Δ fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) (fun x => d) 0 =
    ↑(2 * (z * PhyslibQuantumOptics.tone fceo d).re)
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`
- `hN : 0 < N`
- `halias : ∃ k, 2 * fceo * Δ = ↑k`

### `PhyslibQuantumOptics.quadratureCurrent_delay`

At the alias rate a constant delay produces exactly the same
demodulated quadrature sample on every clock tick.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_delay {N : ℕ} (hN : 0 < N) (d : ℝ) :
  PhyslibQuantumOptics.jitteredRF N (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent (fun x => d)
      0 =
    ↑(-4 * Real.sin (2 * Real.pi * 20 * d))
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumOptics.quadratureCurrent_delay_ne_zero`

At 40 million samples per second, delaying every sample by 1 ns
makes the noiseless quadrature readout nonzero for every nonempty record.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_delay_ne_zero {N : ℕ} (hN : 0 < N) :
  PhyslibQuantumOptics.jitteredRF N (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent
      (fun x => 1 / 1000) 0 ≠
    0
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibQuantumOptics.quadratureCurrent_jitter_le`

In microseconds, 1 ns is 0.001. Each of the two signed 20 MHz
lines has magnitude two, so the total error budget is 0.1 + 0.16π.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_jitter_le {N : ℕ} (hN : 0 < N) (Δ : ℝ) {δ : ℕ → ℝ}
  {e : ℕ → ℂ} (hδ : ∀ m < N, |δ m| ≤ 1 / 1000) (he : ∀ m < N, ‖e m‖ ≤ 1 / 10) :
  ‖PhyslibQuantumOptics.jitteredRF N Δ 20 PhyslibQuantumOptics.quadratureCurrent δ e -
        PhyslibQuantumOptics.sampledRF N Δ 20 PhyslibQuantumOptics.quadratureCurrent 0‖ ≤
    0.1 + 0.16 * Real.pi
```

Hypotheses:

- `hN : 0 < N`
- `hδ : ∀ m < N, |δ m| ≤ 1 / 1000`
- `he : ∀ m < N, ‖e m‖ ≤ 1 / 10`

### `PhyslibQuantumOptics.quadratureCurrent_jitter`

With a positive even sample count, the two rates remain on opposite
sides of threshold one. Their timing and additive errors may differ.

```lean
theorem PhyslibQuantumOptics.quadratureCurrent_jitter {N : ℕ} (hN : 0 < N) {δ₁ δ₂ : ℕ → ℝ} {e₁ e₂ : ℕ → ℂ}
  (hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000) (hδ₂ : ∀ m < 2 * N, |δ₂ m| ≤ 1 / 1000)
  (he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10) (he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10) :
  ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 40) 20 PhyslibQuantumOptics.quadratureCurrent δ₁
          e₁‖ <
      0.61 ∧
    1.39 <
      ‖PhyslibQuantumOptics.jitteredRF (2 * N) (1 / 80) 20 PhyslibQuantumOptics.quadratureCurrent δ₂
          e₂‖
```

Hypotheses:

- `hN : 0 < N`
- `hδ₁ : ∀ m < 2 * N, |δ₁ m| ≤ 1 / 1000`
- `hδ₂ : ∀ m < 2 * N, |δ₂ m| ≤ 1 / 1000`
- `he₁ : ∀ m < 2 * N, ‖e₁ m‖ ≤ 1 / 10`
- `he₂ : ∀ m < 2 * N, ‖e₂ m‖ ≤ 1 / 10`
