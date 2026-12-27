# Distinguishing shelving by two empty windows

Module `PhyslibQuantumOptics.Sources.QuietWindows`, source [`PhyslibQuantumOptics/Sources/QuietWindows.lean`](../../../PhyslibQuantumOptics/Sources/QuietWindows.lean).

## Overview

Keep the drive on, observe the bright transition twice and discard the
record in between. The atom is not prepared again in the gap. One
upper bound uses uniform decay of a weighted trace for two levels.
A lower bound keeps just the population originally shelved and still
dark at the end of the two windows.

## Key results

* `pair_bound` holds for any positive input and any unobserved gap.
* `shelved_bound` allows arbitrary nonnegative gate lengths and gap.
* `ordinary_quiet` and `shelved_quiet` give separated probability
  bounds in the matched-rate experiment.

## Hypotheses

Rates and durations use the inverse lifetime and lifetime as units.
In the example the two-level drive is one and the squared shelving
drive is 25/12. Both detunings are −1/2 at the nominal setting. A
fraction 1/100 of the excited population decay shelves the second
atom and its incoherent return rate is 1/100. Count only bright
photons with efficiency 1/2 and independent background rate 1/100.

### `PhyslibQuantumOptics.Detector.pair_bound`

The unobserved gap preserves trace. The second application of the
gate inequality needs only positivity of the surviving state.

```lean
theorem PhyslibQuantumOptics.Detector.pair_bound {d T U G : ℝ}
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hd : |d + 1 / 2| ≤ 1 / 30) (hT : 0 ≤ T)
  (hG : 0 ≤ G) (hU : 0 ≤ U) (hρ : Matrix.PosSemidef ρ) :
  PhyslibQuantumOptics.Detector.pair (PhyslibQuantumMechanics.AtomicPhysics.drive d 1)
      (PhyslibQuantumMechanics.AtomicPhysics.decay 1) () (1 / 2) (1 / 100) T G U ρ 0 0 ≤
    (23 / 15) ^ 2 * Real.exp (-(13 / 100) * (T + U)) * PhyslibQuantumOptics.Detector.mass ρ
```

Hypotheses:

- `hd : |d + 1 / 2| ≤ 1 / 30`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`
- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Detector.shelved_gate`

The dark diagonal element after a monitored gate is at least
its initial value times the probability of no return and no background.

```lean
theorem PhyslibQuantumOptics.Detector.shelved_gate {Γ β κ η T : ℝ} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 < κ) (hη : η ≤ 1) (Δ Ω b : ℝ) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hρ : Matrix.PosSemidef ρ) (hT : 0 ≤ T) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark ρ * Real.exp (-(κ + b) * T) ≤
    PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark
      ((PhyslibQuantumOptics.Detector.noClick
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
          (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) 0 η b T)
        ρ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hη : η ≤ 1`
- `hρ : Matrix.PosSemidef ρ`
- `hT : 0 ≤ T`

### `PhyslibQuantumOptics.Detector.shelved_bound`

Only the two live times incur a background penalty. The return
rate applies throughout the observing sequence, including the gap.

```lean
theorem PhyslibQuantumOptics.Detector.shelved_bound {Γ β κ η T G U : ℝ} (hΓ : 0 < Γ) (hβ : β ∈ Set.Icc 0 1)
  (hκ : 0 < κ) (hη : η ≤ 1) (Δ Ω b : ℝ) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hρ : Matrix.PosSemidef ρ) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U) :
  PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark ρ *
      Real.exp (-κ * (T + G + U) - b * (T + U)) ≤
    PhyslibQuantumOptics.Detector.pair (PhyslibQuantumMechanics.AtomicPhysics.Shelving.drive Δ Ω)
      (PhyslibQuantumMechanics.AtomicPhysics.Shelving.jumps Γ β κ) 0 η b T G U ρ 0 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 < κ`
- `hη : η ≤ 1`
- `hρ : Matrix.PosSemidef ρ`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`

### `PhyslibQuantumOptics.Detector.ordinary`

Two equal windows of 20 lifetimes each. The atom is freely driven
for another ten lifetimes in the gap.

```lean
def PhyslibQuantumOptics.Detector.ordinary (d : ℝ) : ℕ → ℕ → ℝ
```

Definition:

```lean
def ordinary (d : ℝ) : ℕ → ℕ → ℝ :=
  pair (drive d 1) (decay 1) () (1/2) (1/100) 20 10 20 (stationary 1 d 1)
```

### `PhyslibQuantumOptics.Detector.shelved`

The same observation on a stationary atom with a dark state.

```lean
def PhyslibQuantumOptics.Detector.shelved (Ω : ℝ) : ℕ → ℕ → ℝ
```

Definition:

```lean
def shelved (Ω : ℝ) : ℕ → ℕ → ℝ :=
  pair (Shelving.drive (-1/2) Ω) (Shelving.jumps 1 (1/100) (1/100)) 0
    (1/2) (1/100) 20 10 20 (Shelving.stationary 1 (-1/2) Ω (1/100) (1/100))
```

### `PhyslibQuantumOptics.Detector.gate_comparison`

A numerical bound for two live gates of twenty lifetimes each.
This comparison also applies to subensembles satisfying the same
differential inequality at each instant.

```lean
theorem PhyslibQuantumOptics.Detector.gate_comparison :
  (23 / 15) ^ 2 * Real.exp (-(13 / 100) * (20 + 20)) < 13 / 1000
```

### `PhyslibQuantumOptics.Detector.ordinary_quiet`

The two-level probability is below 1.3 per cent throughout the
detuning band. The numerical comparison uses only analytic bounds.

```lean
theorem PhyslibQuantumOptics.Detector.ordinary_quiet {d : ℝ} (hd : |d + 1 / 2| ≤ 1 / 30) :
  PhyslibQuantumOptics.Detector.ordinary d 0 0 < 13 / 1000
```

Hypotheses:

- `hd : |d + 1 / 2| ≤ 1 / 30`

### `PhyslibQuantumOptics.Detector.shelved_quiet`

More than a tenth of the matched shelving records are empty in both
gates, even counting only atoms initially dark that never returned.

```lean
theorem PhyslibQuantumOptics.Detector.shelved_quiet {Ω : ℝ} (hΩ : Ω ^ 2 = 25 / 12) :
  513 / 5000 < PhyslibQuantumOptics.Detector.shelved Ω 0 0
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`
