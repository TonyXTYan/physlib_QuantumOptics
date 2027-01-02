# Counting photons from a driven atom

Module `PhyslibQuantumOptics.Sources.DrivenFluorescence`, source [`PhyslibQuantumOptics/Sources/DrivenFluorescence.lean`](../../../PhyslibQuantumOptics/Sources/DrivenFluorescence.lean).

## Overview

Use the same Hamiltonian and radiative jump for the count rate,
the stationary state and the recovery after a count. The atom starts
in its stationary state. Given a count, the normalised state becomes
the ground state. All subsequent jumps are included in the evolution.

## Key results

* `single_eq` gives the photon rate for any detuning.
* `correlation_zero` and `correlation_limit` show perfect antibunching
  at zero delay and recovery of the uncorrelated value at long delay.
* `correlation_resonant` identifies the full analytic curve, including
  critical damping, with the matrix exponential on resonance.
* `sequence_resonant` gives every order as a product over successive delays.
* `surplus_bound` controls the integral of the conditional excess rate
  at every detuning.

## Hypotheses

Use a stationary two-level emitter, positive population decay rate Γ,
real nonzero Rabi frequency Ω, drive minus atomic detuning Δ, a single
radiative channel and the photon-counting regression rule of
`Fluorescence`. Only forward evolution describes a physical delay.

### `PhyslibQuantumOptics.Fluorescence.single`

Mean ideal detection rate.

```lean
def PhyslibQuantumOptics.Fluorescence.single (Γ Δ Ω : ℝ) : ℝ
```

Definition:

```lean
def single (Γ Δ Ω : ℝ) := rate Γ (stationary Γ Δ Ω)
```

### `PhyslibQuantumOptics.Fluorescence.correlation`

Normalised ordered coincidence density at nonnegative delay.

```lean
def PhyslibQuantumOptics.Fluorescence.correlation (Γ Δ Ω t : ℝ) : ℝ
```

Definition:

```lean
def correlation (Γ Δ Ω : ℝ) := g2 Γ (stationary Γ Δ Ω) (propagate Γ Δ Ω)
```

### `PhyslibQuantumOptics.Fluorescence.single_eq`

The ideal mean signal equals the stationary scattering rate.

```lean
theorem PhyslibQuantumOptics.Fluorescence.single_eq (Γ Δ Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω =
    PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω
```

### `PhyslibQuantumOptics.Fluorescence.single_pos`

A nonzero drive and a positive linewidth give a positive normalisation.

```lean
theorem PhyslibQuantumOptics.Fluorescence.single_pos {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  0 < PhyslibQuantumOptics.Fluorescence.single Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.rate_jumpRate`

Counting and dynamics use exactly the same jump.

```lean
theorem PhyslibQuantumOptics.Fluorescence.rate_jumpRate {Γ : ℝ} (hΓ : 0 < Γ)
  (ρ : PhyslibQuantumOptics.Fluorescence.State) :
  PhyslibQuantumOptics.Fluorescence.rate Γ ρ = PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ ρ
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.recovery`

After a detection the atom starts in its ground state.

```lean
def PhyslibQuantumOptics.Fluorescence.recovery (Γ Δ Ω t : ℝ) : PhyslibQuantumMechanics.AtomicPhysics.Mat
```

Definition:

```lean
def recovery (Γ Δ Ω t : ℝ) := propagate Γ Δ Ω t ground
```

### `PhyslibQuantumOptics.Fluorescence.recovery_bloch`

The reset state follows the optical Bloch equations without conditioning on further clicks.

```lean
theorem PhyslibQuantumOptics.Fluorescence.recovery_bloch {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) :
  PhyslibQuantumMechanics.AtomicPhysics.Bloch Γ Δ Ω
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.xCoord
        (PhyslibQuantumOptics.Fluorescence.recovery Γ Δ Ω t))
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.yCoord
        (PhyslibQuantumOptics.Fluorescence.recovery Γ Δ Ω t))
    fun t =>
    PhyslibQuantumMechanics.AtomicPhysics.population
      (PhyslibQuantumOptics.Fluorescence.recovery Γ Δ Ω t)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.correlation_population`

The ideal correlation is the excited population relative to its stationary value.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_population {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω t =
    PhyslibQuantumMechanics.AtomicPhysics.population
        (PhyslibQuantumOptics.Fluorescence.recovery Γ Δ Ω t) /
      PhyslibQuantumMechanics.AtomicPhysics.excitation Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.correlation_zero`

A second photon cannot be emitted immediately after the first.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_zero {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω 0 = 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.correlation_limit`

The atom forgets the reset at every detuning.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_limit {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) :
  Filter.Tendsto (PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω) Filter.atTop (nhds 1)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.recovery_resonant`

The exact open-system dynamics meet the resonance equations from the reset.

```lean
theorem PhyslibQuantumOptics.Fluorescence.recovery_resonant {Γ : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
    (fun t =>
      PhyslibQuantumMechanics.AtomicPhysics.population
        (PhyslibQuantumOptics.Fluorescence.recovery Γ 0 Ω t))
    fun t =>
    PhyslibQuantumMechanics.AtomicPhysics.yCoord
      (PhyslibQuantumOptics.Fluorescence.recovery Γ 0 Ω t)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.correlation_resonant`

On resonance, the analytic damped Rabi curve is the ideal correlation.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_resonant {Γ Ω : ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.correlation Γ 0 Ω t =
    PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.surplus`

Excess expected photons in the next T units of time following a count,
relative to the unconditional stationary rate.

```lean
def PhyslibQuantumOptics.Fluorescence.surplus (Γ Δ Ω T : ℝ) : ℝ
```

Definition:

```lean
def surplus (Γ Δ Ω T : ℝ) :=
  ∫ t in (0 : ℝ)..T, single Γ Δ Ω * (correlation Γ Δ Ω t - 1)
```

### `PhyslibQuantumOptics.Fluorescence.surplus_eq`

The conditional excess is the integral of the departure from the steady jump rate.

```lean
theorem PhyslibQuantumOptics.Fluorescence.surplus_eq {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) (T : ℝ) :
  PhyslibQuantumOptics.Fluorescence.surplus Γ Δ Ω T =
    ∫ (t : ℝ) in 0..T,
      Γ *
          PhyslibQuantumMechanics.AtomicPhysics.population
            (PhyslibQuantumOptics.Fluorescence.recovery Γ Δ Ω t) -
        PhyslibQuantumMechanics.AtomicPhysics.scattering Γ Δ Ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.surplus_bound`

The conditional excess approaches a signed offset with a uniform exponential remainder.

```lean
theorem PhyslibQuantumOptics.Fluorescence.surplus_bound {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0) {T : ℝ}
  (hT : 0 ≤ T) :
  |PhyslibQuantumOptics.Fluorescence.surplus Γ Δ Ω T -
        PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω| ≤
    Real.exp (-(Γ * T) / 2) / 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Fluorescence.driven_readout`

The detector example for the actual matrix evolution, with any timing law
whose root mean square error is at most 1/5 in inverse-linewidth units.

```lean
theorem PhyslibQuantumOptics.Fluorescence.driven_readout {μ : MeasureTheory.Measure ℝ}
  [MeasureTheory.IsProbabilityMeasure μ] (hm : MeasureTheory.Integrable (fun t => t ^ 2) μ)
  (hb : ∫ (t : ℝ), t ^ 2 ∂μ ≤ 1 / 25) :
  9 / 25 ≤
      PhyslibQuantumOptics.Fluorescence.exampleCounters.readout 1
        (PhyslibQuantumMechanics.AtomicPhysics.stationary 1 0 1)
        (PhyslibQuantumMechanics.AtomicPhysics.propagate 1 0 1) μ ∧
    PhyslibQuantumOptics.Fluorescence.exampleCounters.readout 1
        (PhyslibQuantumMechanics.AtomicPhysics.stationary 1 0 1)
        (PhyslibQuantumMechanics.AtomicPhysics.propagate 1 0 1) μ ≤
      237 / 625
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hm : MeasureTheory.Integrable (fun t => t ^ 2) μ`
- `hb : ∫ (t : ℝ), t ^ 2 ∂μ ≤ 1 / 25`

### `PhyslibQuantumOptics.Fluorescence.correlation_nonneg`

Positivity follows from the channel acting on the reset state.

```lean
theorem PhyslibQuantumOptics.Fluorescence.correlation_nonneg {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  {t : ℝ} (ht : 0 ≤ t) : 0 ≤ PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `ht : 0 ≤ t`

### `PhyslibQuantumOptics.Fluorescence.sequence_eq`

All orders for a single emitter, at arbitrary detuning.

```lean
theorem PhyslibQuantumOptics.Fluorescence.sequence_eq {Γ Ω : ℝ} (hΓ : 0 < Γ) (Δ : ℝ) (hΩ : Ω ≠ 0)
  (lags : List ℝ) :
  PhyslibQuantumOptics.Fluorescence.gN Γ (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω) lags =
    (List.map (PhyslibQuantumOptics.Fluorescence.correlation Γ Δ Ω) lags).prod
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`

### `PhyslibQuantumOptics.Fluorescence.sequence_resonant`

Closed form on resonance, including any sequence with a zero gap.

```lean
theorem PhyslibQuantumOptics.Fluorescence.sequence_resonant {Γ Ω : ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0)
  (lags : List ℝ) :
  PhyslibQuantumOptics.Fluorescence.gN Γ (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ 0 Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ 0 Ω) lags =
    (List.map (PhyslibQuantumOptics.Fluorescence.curve Γ Ω) lags).prod
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
