# An exponential bound on omitted photon counts

Module `PhyslibQuantumOptics.Sources.CountTail`, source [`PhyslibQuantumOptics/Sources/CountTail.lean`](../../../PhyslibQuantumOptics/Sources/CountTail.lean).

## Overview

Numerical count distributions stop at some largest count n. The event
that the window contains more than n photons requires n + 1 arrivals.
Discount each waiting time u by `exp(−a u)`. A waiting period contributes
at most `Γ/(Γ+a)`, because the conditional emission rate is bounded by Γ.
The sum of the waiting times is at most the window duration T, so undoing
the discount costs at most one factor `exp(a T)` for the whole event.

## Key results

* `discounted_firstRate_le` bounds the discounted arrival probability
  for any initial density matrix.
* `count_tail` bounds the missing mass when counts 0 through n are kept.

## Hypotheses

Use the same ideal two-level photon-counting model as in `CountLaw`.
The decay rate Γ is positive, the detuning and drive are real, and the
window duration and discount rate are nonnegative. This bound concerns
truncation in photon number alone. Discretisation and rounding errors
in numerical probabilities require separate checks.

### `PhyslibQuantumOptics.Fluorescence.discounted_firstRate_le`

The first-emission probability density integrated with an exponential
discount is bounded by the Laplace transform of an exponential wait at
the maximum possible emission rate.

```lean
theorem PhyslibQuantumOptics.Fluorescence.discounted_firstRate_le {Γ T a : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) (hT : 0 ≤ T) (ha : 0 ≤ a) :
  ∫ (u : ℝ) in 0..T, Real.exp (-(a * u)) * PhyslibQuantumOptics.Fluorescence.firstRate Γ Δ Ω ρ u ≤
    Γ / (Γ + a)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
- `hT : 0 ≤ T`
- `ha : 0 ≤ a`

### `PhyslibQuantumOptics.Fluorescence.count_tail`

**Truncation at n photons.** Each additional retained count reduces
the bound by the factor `Γ/(Γ+a)` at a fixed discount rate `a ≥ 0`.
The estimate works uniformly in detuning and drive, including zero drive.

```lean
theorem PhyslibQuantumOptics.Fluorescence.count_tail {Γ T a : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) (hT : 0 ≤ T)
  (ha : 0 ≤ a) (n : ℕ) :
  |1 - ∑ i ∈ Finset.range (n + 1), PhyslibQuantumOptics.Fluorescence.photonCount Γ Δ Ω T i| ≤
    Real.exp (a * T) * (Γ / (Γ + a)) ^ (n + 1)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hT : 0 ≤ T`
- `ha : 0 ≤ a`
