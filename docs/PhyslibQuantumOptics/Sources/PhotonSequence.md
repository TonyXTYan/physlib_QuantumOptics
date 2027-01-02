# Counting any number of photons from one emitter

Module `PhyslibQuantumOptics.Sources.PhotonSequence`, source [`PhyslibQuantumOptics/Sources/PhotonSequence.lean`](../../../PhyslibQuantumOptics/Sources/PhotonSequence.lean).

## Overview

Specify `n` observation times in increasing order by the `n − 1` delays
between adjacent observations. After each photon the two-level atom
returns to the same ground state, whatever its state just before the
count. The remaining dependence on the previous counts is a scalar weight.
This gives a product of pair correlations for the full normalised moment.

## Key results

* `gN_eq` factors the correlation into one factor per delay, also off resonance.
* `gN_zero` gives zero weight to coincident observations.
* `gN_resonant` inserts the analytic damped response at every delay.
* `gN_resonant_zero_iff` rules out any other zeros on resonance.

## Hypotheses

The photon-counting regression assumption extends to all observation times.
Use one transition, stationary positive intensity and unconditional evolution
between counts. Other photons may be emitted in between. The formula gives normally
ordered moments. Waiting-time densities would require conditioning on no
intervening emission.
The factorisation requires homogeneity and real excited populations after a
ground-state start at the specified delays. Physical delays are nonnegative.

### `PhyslibQuantumOptics.Fluorescence.sequenceState`

Starting immediately after a count, advance by each specified delay
and apply the jump again. Keep the unnormalised weight.

```lean
def PhyslibQuantumOptics.Fluorescence.sequenceState (Γ : ℝ)
  (E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State)
  (A : PhyslibQuantumOptics.Fluorescence.State) : List ℝ → PhyslibQuantumOptics.Fluorescence.State
```

Definition:

```lean
def sequenceState (Γ : ℝ) (E : ℝ → State → State) (A : State) : List ℝ → State
  | [] => A
  | t :: ts => sequenceState Γ E (jump Γ (E t A)) ts
```

### `PhyslibQuantumOptics.Fluorescence.gN`

Normalised moment of order `lags.length + 1` for a stationary source.
The first jump happens at time zero.

```lean
def PhyslibQuantumOptics.Fluorescence.gN (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State)
  (E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State)
  (lags : List ℝ) : ℝ
```

Definition:

```lean
def gN (Γ : ℝ) (ρ : State) (E : ℝ → State → State) (lags : List ℝ) : ℝ :=
  (sequenceState Γ E (jump Γ ρ) lags).trace.re / rate Γ ρ ^ (lags.length + 1)
```

### `PhyslibQuantumOptics.Fluorescence.gN_pair`

For two observations this is the ordinary pair correlation.

```lean
theorem PhyslibQuantumOptics.Fluorescence.gN_pair (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State)
  (E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.gN Γ ρ E [t] = PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t
```

### `PhyslibQuantumOptics.Fluorescence.gN_eq`

**Photon correlations of all orders** factor over the successive
observation delays for an emitter with one reset state.

```lean
theorem PhyslibQuantumOptics.Fluorescence.gN_eq {Γ : ℝ} {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (lags : List ℝ) (hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0) :
  PhyslibQuantumOptics.Fluorescence.gN Γ ρ E lags =
    (List.map (PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E) lags).prod
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : 0 < (ρ 1 1).re`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0`

### `PhyslibQuantumOptics.Fluorescence.gN_zero`

A zero delay between two specified observations kills the whole moment.

```lean
theorem PhyslibQuantumOptics.Fluorescence.gN_zero {Γ : ℝ} {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
  (h0 : ∀ (A : PhyslibQuantumOptics.Fluorescence.State), E 0 A = A)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (lags : List ℝ) (hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0)
  (hz : 0 ∈ lags) : PhyslibQuantumOptics.Fluorescence.gN Γ ρ E lags = 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : 0 < (ρ 1 1).re`
- `hi : (ρ 1 1).im = 0`
- `h0 : ∀ (A : PhyslibQuantumOptics.Fluorescence.State), E 0 A = A`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0`
- `hz : 0 ∈ lags`

### `PhyslibQuantumOptics.Fluorescence.gN_resonant`

The full resonant moment is the product of the explicit Bloch curves.

```lean
theorem PhyslibQuantumOptics.Fluorescence.gN_resonant {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {y : ℝ → ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2))
  (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (h :
    PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
      (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y)
  (lags : List ℝ) (hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0) :
  PhyslibQuantumOptics.Fluorescence.gN Γ ρ E lags =
    (List.map (PhyslibQuantumOptics.Fluorescence.curve Γ Ω) lags).prod
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y`
- `hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0`

### `PhyslibQuantumOptics.Fluorescence.gN_resonant_zero_iff`

With nonzero resonant drive and nonnegative delays, the only vanishing
moments are those with two observations at the same time.

```lean
theorem PhyslibQuantumOptics.Fluorescence.gN_resonant_zero_iff {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {y : ℝ → ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2))
  (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (h :
    PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
      (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y)
  (lags : List ℝ) (hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0)
  (ht : ∀ t ∈ lags, 0 ≤ t) : PhyslibQuantumOptics.Fluorescence.gN Γ ρ E lags = 0 ↔ 0 ∈ lags
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y`
- `hr : ∀ t ∈ lags, (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).im = 0`
- `ht : ∀ t ∈ lags, 0 ≤ t`
