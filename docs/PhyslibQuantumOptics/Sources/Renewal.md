# Photon counts from successive waiting times

Module `PhyslibQuantumOptics.Sources.Renewal`, source [`PhyslibQuantumOptics/Sources/Renewal.lean`](../../../PhyslibQuantumOptics/Sources/Renewal.lean).

## Overview

The first photon need not have the same waiting law as a photon after a
reset. Use density `f₀` for the first delay and `f` after every emission.
The window has length `T`. Either no photon arrives or the first arrives
at `u ≤ T` and counting starts afresh in a window of length `T − u`.

For a fixed finite window the chance of a further arrival is bounded
above by `p = ∫₀ᵀ f < 1`. The error after summing the first n terms is
controlled by a quadratic polynomial in n times a geometric factor.
This proves normalisation and both moment identities without interchanging
an infinite series and an integral.

## Key results

* `count_nonneg` gives nonnegative count probabilities, including at zero time.
* `truncation_error` bounds the missed probability for a finite count cutoff.
* `hasSum_count` proves normalisation from just the two waiting densities.
* `law` identifies the first two factorial moments with the predictions
  of the renewal equations.

## Hypotheses

Use continuous waiting densities, nonnegative for nonnegative delays,
with strictly positive survival at every finite time. The renewal model
assumes identical independent waits after a reset. It allows a positive
probability of never seeing another photon. The moment formulas take
continuous solutions of the two ground-state renewal equations as inputs.

### `PhyslibQuantumOptics.Fluorescence.Renewal.conv`

Convolution over the time available since the window opened.

```lean
def PhyslibQuantumOptics.Fluorescence.Renewal.conv (f g : ℝ → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, f u * g (t - u)
```

### `PhyslibQuantumOptics.Fluorescence.Renewal.continuous_conv`

With continuous inputs, the time convolution is continuous.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.continuous_conv {f g : ℝ → ℝ} (hf : Continuous f)
  (hg : Continuous g) : Continuous (PhyslibQuantumOptics.Fluorescence.Renewal.conv f g)
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`

### `PhyslibQuantumOptics.Fluorescence.Renewal.Waiting`

A waiting density with positive survival at every finite time.

```lean
structure PhyslibQuantumOptics.Fluorescence.Renewal.Waiting (f : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Waiting (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ t, 0 ≤ t → 0 ≤ f t
  mass_lt_one : ∀ t, 0 ≤ t → (∫ u in (0 : ℝ)..t, f u) < 1
```

### `PhyslibQuantumOptics.Fluorescence.Renewal.count`

Probability of exactly n counts during time t. The first waiting
density is `f₀` and the one following every reset is `f`.

```lean
def PhyslibQuantumOptics.Fluorescence.Renewal.count (f₀ f : ℝ → ℝ) : ℕ → ℝ → ℝ
```

Definition:

```lean
def count (f₀ f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => 1 - ∫ u in (0 : ℝ)..t, f₀ u
  | n + 1 => conv f₀ (count f f n)
```

### `PhyslibQuantumOptics.Fluorescence.Renewal.continuous_count`

The probability of each count varies continuously with the window length.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.continuous_count {f₀ f : ℝ → ℝ}
  (h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀)
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (n : ℕ) :
  Continuous (PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n)
```

Hypotheses:

- `h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀`
- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`

### `PhyslibQuantumOptics.Fluorescence.Renewal.count_nonneg`

Only nonnegative waiting times are used in a physical window.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.count_nonneg {f₀ f : ℝ → ℝ} {t : ℝ}
  (h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀)
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (n : ℕ) (ht : 0 ≤ t) :
  0 ≤ PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n t
```

Hypotheses:

- `h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀`
- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.Renewal.Waiting.conv_bound`

On a finite window the time convolution contracts the uniform bound
by at least the probability that no photon arrives before the window ends.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.Waiting.conv_bound {f g : ℝ → ℝ} {T t : ℝ}
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (hg : Continuous g) {M : ℝ}
  (hM : ∀ x ∈ Set.Icc 0 T, |g x| ≤ M) (ht : t ∈ Set.Icc 0 T) :
  |PhyslibQuantumOptics.Fluorescence.Renewal.conv f g t| ≤ (∫ (u : ℝ) in 0..T, f u) * M
```

Hypotheses:

- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`
- `hg : Continuous g`
- `hM : ∀ x ∈ Set.Icc 0 T, |g x| ≤ M`
- `ht : t ∈ Set.Icc 0 T`

## Quadratic functions of the count

For mass, mean and second factorial moment take respectively the three
coordinate vectors for `(a,d,e)`. Counting one photon shifts the coefficients
to `(a+d,d+2e,e)`. The same shift acts on a finite sum and its predicted value.

## Total probability without assumptions on moments

### `PhyslibQuantumOptics.Fluorescence.Renewal.truncation_error`

Keeping counts from zero through n misses at most the chance of the
first arrival times the nth power of the chance of a post-reset arrival,
each evaluated over the whole observation window.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.truncation_error {f₀ f : ℝ → ℝ} {T : ℝ}
  (h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀)
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (n : ℕ) (hT : 0 ≤ T) :
  |1 - ∑ i ∈ Finset.range (n + 1), PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f i T| ≤
    (∫ (u : ℝ) in 0..T, f₀ u) * (∫ (u : ℝ) in 0..T, f u) ^ n
```

Hypotheses:

- `h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀`
- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.Renewal.hasSum_count`

The count probabilities sum to one, even without knowing the mean.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.hasSum_count {f₀ f : ℝ → ℝ} {T : ℝ}
  (h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀)
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (hT : 0 ≤ T) :
  HasSum (fun n => PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n T) 1
```

Hypotheses:

- `h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀`
- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`
- `hT : 0 ≤ T`

## First and second factorial moments

### `PhyslibQuantumOptics.Fluorescence.Renewal.law`

The count law has mass one, mean given by the first renewal integral
and second factorial moment given by the second renewal integral. The
first density may differ from the density between successive photons.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.law {f₀ f m b : ℝ → ℝ} {T : ℝ}
  (h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀)
  (hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f) (hm : Continuous m) (hb : Continuous b)
  (em :
    ∀ (t : ℝ), 0 ≤ t → m t = PhyslibQuantumOptics.Fluorescence.Renewal.conv f (fun u => 1 + m u) t)
  (eb :
    ∀ (t : ℝ),
      0 ≤ t → b t = PhyslibQuantumOptics.Fluorescence.Renewal.conv f (fun u => 2 * m u + b u) t)
  (hT : 0 ≤ T) :
  (∀ (n : ℕ), 0 ≤ PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n T) ∧
    HasSum (fun n => PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n T) 1 ∧
      HasSum (fun n => PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n T * ↑n)
          (PhyslibQuantumOptics.Fluorescence.Renewal.conv f₀ (fun u => 1 + m u) T) ∧
        HasSum (fun n => PhyslibQuantumOptics.Fluorescence.Renewal.count f₀ f n T * (↑n * (↑n - 1)))
          (PhyslibQuantumOptics.Fluorescence.Renewal.conv f₀ (fun u => 2 * m u + b u) T)
```

Hypotheses:

- `h₀ : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f₀`
- `hf : PhyslibQuantumOptics.Fluorescence.Renewal.Waiting f`
- `hm : Continuous m`
- `hb : Continuous b`
- `em : ∀ (t : ℝ), 0 ≤ t → m t = PhyslibQuantumOptics.Fluorescence.Renewal.conv f (fun u => 1 + m u) t`
- `eb : ∀ (t : ℝ), 0 ≤ t → b t = PhyslibQuantumOptics.Fluorescence.Renewal.conv f (fun u => 2 * m u + b u) t`
- `hT : 0 ≤ T`
