# Bounds on the rise and decay of the fluorescence correlation

Module `PhyslibQuantumOptics.Sources.ResonanceBounds`, source [`PhyslibQuantumOptics/Sources/ResonanceBounds.lean`](../../../PhyslibQuantumOptics/Sources/ResonanceBounds.lean).

## Overview

A single envelope works at every drive strength, even across critical
damping. Write `g` for the normalised fluorescence curve, `T` for its
transient and `R = 1 − g − Γ T/2`. The quantity
`exp(Γ t) (R² + Ω² T²)` decreases. This controls `R`, then `T` by
integrating `T' + Γ T = R`. No estimate divides by the oscillation frequency.

## Key results

* `curve_envelope` gives `|1 − g(t)| ≤ 2 exp(−Γ t/2) − exp(−Γ t)`.
* `curve_tendsto_one` gives recovery at long delay.
* `curve_weak_limit` shows that the lower envelope is sharp.
* `curve_le_quadratic` gives a short-delay bound for a detector of finite resolution.

## Hypotheses

These are bounds on the resonant solution from a ground-state start, with
positive spontaneous decay rate and constant real drive, at nonnegative delay.
The interpretation as a normalised correlation requires nonzero count rate.

### `PhyslibQuantumOptics.Fluorescence.curve_envelope`

One envelope for every drive strength. It also bounds the overshoot.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_envelope {Γ t : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
  |1 - PhyslibQuantumOptics.Fluorescence.curve Γ Ω t| ≤
    2 * Real.exp (-(Γ / 2 * t)) - Real.exp (-(Γ * t))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.curve_tendsto_one`

At long delay the fluorescence correlation tends to one.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_tendsto_one {Γ : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) :
  Filter.Tendsto (PhyslibQuantumOptics.Fluorescence.curve Γ Ω) Filter.atTop (nhds 1)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.curve_lower`

The recovery is at least as large as in the weak-drive limit.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_lower {Γ t : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
  (1 - Real.exp (-(Γ / 2 * t))) ^ 2 ≤ PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.curve_pos`

A nonzero delay gives a strictly positive normalised pair density.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_pos {Γ t : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 < t) :
  0 < PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 < t`

### `PhyslibQuantumOptics.Fluorescence.curve_le_quadratic`

The short-delay quadratic bound, valid even if the observation window
extends beyond the first oscillation.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_le_quadratic {Γ t : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) (ht : 0 ≤ t) :
  PhyslibQuantumOptics.Fluorescence.curve Γ Ω t ≤ (Γ ^ 2 + 2 * Ω ^ 2) * t ^ 2 / 4
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.curve_weak_limit`

The lower bound is sharp in the weak-drive limit. At zero drive itself
the emitter is dark and there is no normalised measurement.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_weak_limit {Γ : ℝ} (hΓ : 0 < Γ) (t : ℝ) :
  Filter.Tendsto (fun Ω => PhyslibQuantumOptics.Fluorescence.curve Γ Ω t) (nhds 0)
    (nhds ((1 - Real.exp (-(Γ / 2 * t))) ^ 2))
```

Hypotheses:

- `hΓ : 0 < Γ`
