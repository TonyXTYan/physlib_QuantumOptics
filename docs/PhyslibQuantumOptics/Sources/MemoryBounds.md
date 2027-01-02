# How a gap erases the memory of fluorescence counts

Module `PhyslibQuantumOptics.Sources.MemoryBounds`, source [`PhyslibQuantumOptics/Sources/MemoryBounds.lean`](../../../PhyslibQuantumOptics/Sources/MemoryBounds.lean).

## Overview

The deviation of the one-window variance from a straight line decays
exponentially. In a mixed finite difference across a positive gap the
whole line cancels. For adjacent windows its intercept survives, so
the covariance need not go to zero even for very long records. The
corresponding *correlation coefficient* also involves both variances.

## Key results

* `gap_bound` bounds the covariance uniformly in both window lengths.
* `adjacent_bound` controls the approach to the limiting covariance
  −R A. Here R is the stationary rate and A is half the coefficient
  of 1/T in the finite-window Mandel parameter.
* `opposite_signs` gives two sources with identical brightness and
  opposite signs of covariance for adjacent windows that are both
  at least ten lifetimes long.

## Hypotheses

Use stationary two-level emission at a fixed nonzero drive and positive
linewidth. Durations and the unobserved gap are nonnegative. The two
examples use linewidth units and ideal registration.

### `PhyslibQuantumOptics.Fluorescence.Ideal.gap_bound`

Uniform decay across a gap, regardless of the lengths on either side.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.gap_bound {Γ Ω t g s : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (ht : 0 ≤ t) (hg : 0 ≤ g) (hs : 0 ≤ s) :
  |PhyslibQuantumOptics.Fluorescence.Ideal.memory Γ Δ Ω t g s| ≤
    4 * PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω / Γ * Real.exp (-(Γ * g) / 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `ht : 0 ≤ t`
- `hg : 0 ≤ g`
- `hs : 0 ≤ s`

### `PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_bound`

For adjacent windows both at least T long, the constant term in the
one-window variance leaves a covariance of −R A up to this explicit error.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.adjacent_bound {Γ Ω t s T : ℝ} (hΓ : 0 < Γ) (Δ : ℝ)
  (hΩ : Ω ≠ 0) (hT : 0 ≤ T) (ht : T ≤ t) (hs : T ≤ s) :
  |PhyslibQuantumOptics.Fluorescence.Ideal.memory Γ Δ Ω t 0 s +
        PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω *
          PhyslibQuantumOptics.Fluorescence.countCorrection Γ Δ Ω| ≤
    3 * PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω / Γ * Real.exp (-(Γ * T) / 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 ≤ T`
- `ht : T ≤ t`
- `hs : T ≤ s`

### `PhyslibQuantumOptics.Fluorescence.Ideal.opposite_signs`

Two sources with the same mean rate 1/4 and perfect zero-delay
antibunching have *opposite* signs of adjacent count covariance.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Ideal.opposite_signs {t s : ℝ} (ht : 10 ≤ t) (hs : 10 ≤ s) :
  PhyslibQuantumOptics.Fluorescence.single 1 0 √(1 / 2) = 1 / 4 ∧
    PhyslibQuantumOptics.Fluorescence.single 1 (-1 / 2) 1 = 1 / 4 ∧
      PhyslibQuantumOptics.Fluorescence.correlation 1 0 (√(1 / 2)) 0 = 0 ∧
        PhyslibQuantumOptics.Fluorescence.correlation 1 (-1 / 2) 1 0 = 0 ∧
          PhyslibQuantumOptics.Fluorescence.Ideal.memory 1 0 (√(1 / 2)) t 0 s < 0 ∧
            0 < PhyslibQuantumOptics.Fluorescence.Ideal.memory 1 (-1 / 2) 1 t 0 s
```

Hypotheses:

- `ht : 10 ≤ t`
- `hs : 10 ≤ s`
