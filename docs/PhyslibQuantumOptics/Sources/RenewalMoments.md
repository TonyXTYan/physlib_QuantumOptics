# Factorial moments from a renewal equation

Module `PhyslibQuantumOptics.Sources.RenewalMoments`, source [`PhyslibQuantumOptics/Sources/RenewalMoments.lean`](../../../PhyslibQuantumOptics/Sources/RenewalMoments.lean).

## Overview

The first photon in an interval has a different waiting-time law from
the next ones if the emitter starts in its stationary state. Split the
mean emission density at that first jump. Integrating once gives the
mean count. Convolving the density with twice the mean after reset
gives the second factorial moment.

## Key results

* `conv_assoc` puts the two orders of integration over the time-ordered
  triangle in correspondence.
* `moment_step` shows that the integrals of the emission densities solve
  the recursion for the first two count moments.

## Hypotheses

The emission and first-arrival densities are continuous and obey a
renewal equation on nonnegative times. The post-jump state is fixed.

### `PhyslibQuantumOptics.Fluorescence.Renewal.conv_assoc`

Causal convolution is associative on nonnegative times.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.conv_assoc {f g h : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
  (hg : Continuous g) (hh : Continuous h) (hT : 0 ≤ T) :
  PhyslibQuantumOptics.Fluorescence.Renewal.conv
      (PhyslibQuantumOptics.Fluorescence.Renewal.conv f g) h T =
    PhyslibQuantumOptics.Fluorescence.Renewal.conv f
      (PhyslibQuantumOptics.Fluorescence.Renewal.conv g h) T
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`
- `hh : Continuous h`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.Renewal.moment_step`

Apply any continuous reward h to the renewal equation for the
event density g₀. The first event contributes h and starts a new
copy with density g. This gives both moment recursions, by taking h
equal to one and to twice the mean count following a reset.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Renewal.moment_step {f g h : ℝ → ℝ} {T : ℝ} {g₀ : ℝ → ℝ}
  (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
  (he : ∀ (t : ℝ), 0 ≤ t → g₀ t = f t + PhyslibQuantumOptics.Fluorescence.Renewal.conv f g t)
  (hT : 0 ≤ T) :
  PhyslibQuantumOptics.Fluorescence.Renewal.conv g₀ h T =
    PhyslibQuantumOptics.Fluorescence.Renewal.conv f
      (fun u => h u + PhyslibQuantumOptics.Fluorescence.Renewal.conv g h u) T
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`
- `hh : Continuous h`
- `he : ∀ (t : ℝ), 0 ≤ t → g₀ t = f t + PhyslibQuantumOptics.Fluorescence.Renewal.conv f g t`
- `hT : 0 ≤ T`
