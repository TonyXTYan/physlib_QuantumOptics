# Covariance from one-window variances

Module `PhyslibQuantumOptics.Sources.WindowMemory`, source [`PhyslibQuantumOptics/Sources/WindowMemory.lean`](../../../PhyslibQuantumOptics/Sources/WindowMemory.lean).

## Overview

For a stationary emitter let V(t) be the variance of a count over time
t. The covariance of counts of lengths t and s with a gap g equals
`(V(t+g+s) - V(t+g) - V(g+s) + V(g))/2`. This identifies the covariance
of the quantum count maps with a formula involving only one-window
statistics. The two windows need not have equal lengths.

## Key results

* `covariance_sum` sums the centred product against the joint law.
* `adjacent_covariance` uses the distribution of the combined count.
* `separated_covariance` handles a gap with unobserved emissions.

## Hypotheses

Use a stationary two-level atom with constant coefficients, positive
population decay, nonzero drive and ideal photon detection. Keep all
the jumps in the unconditional dynamics during the gap.

### `PhyslibQuantumOptics.Fluorescence.Ideal.variance`

Variance for a single window from the exact finite-time Mandel parameter.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.variance (Γ Δ Ω t : ℝ) : ℝ
```

Definition:

```lean
def variance (Γ Δ Ω t : ℝ) : ℝ :=
  (1 + mandel Γ Δ Ω t) * (single Γ Δ Ω * t)
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.memory`

Covariance via the product of marked count maps.

```lean
def PhyslibQuantumOptics.Fluorescence.Ideal.memory (Γ Δ Ω t g s : ℝ) : ℝ
```

Definition:

```lean
def memory (Γ Δ Ω t g s : ℝ) : ℝ :=
  (marked (quiet Γ Δ Ω) (gain Γ) s (propagate Γ Δ Ω g
    (marked (quiet Γ Δ Ω) (gain Γ) t (stationary Γ Δ Ω)))).trace.re -
      (single Γ Δ Ω * t) * (single Γ Δ Ω * s)
```

### `PhyslibQuantumOptics.Fluorescence.Ideal.covariance_sum`

The trace expression equals the covariance summed over all measured pairs.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.covariance_sum {Γ Ω t g s : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
  HasSum
    (fun p =>
      PhyslibQuantumOptics.Fluorescence.Ideal.pair Γ Δ Ω t g s p.1 p.2 *
          (↑p.1 - PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * t) *
        (↑p.2 - PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω * s))
    (PhyslibQuantumOptics.Fluorescence.Ideal.memory Γ Δ Ω t g s)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`

### `PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_covariance`

The covariance of adjacent windows is half the variance gained
when they are combined in place of two independent observations.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_covariance {Γ Ω t s : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (ht : 0 ≤ t) (hs : 0 ≤ s) :
  PhyslibQuantumOptics.Fluorescence.Ideal.memory Γ Δ Ω t 0 s =
    (PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω (t + s) -
          PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω t -
        PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω s) /
      2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `ht : 0 ≤ t`
- `hs : 0 ≤ s`

### `PhyslibQuantumOptics.Fluorescence.Ideal.separated_covariance`

For separated windows the covariance is a mixed finite difference of
one-window variances, including the variance of the unobserved gap.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.separated_covariance {Γ Ω t g s : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
  PhyslibQuantumOptics.Fluorescence.Ideal.memory Γ Δ Ω t g s =
    (PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω (t + g + s) -
            PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω (t + g) -
          PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω (g + s) +
        PhyslibQuantumOptics.Fluorescence.Ideal.variance Γ Δ Ω g) /
      2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`
