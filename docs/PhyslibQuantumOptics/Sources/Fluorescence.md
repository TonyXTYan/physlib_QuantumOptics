# Photon antibunching from a single two-level atom

Module `PhyslibQuantumOptics.Sources.Fluorescence`, source [`PhyslibQuantumOptics/Sources/Fluorescence.lean`](../../../PhyslibQuantumOptics/Sources/Fluorescence.lean).

## Overview

For a stationary emitter with state ρ, the ideal mean count rate is
`I = Re Tr(Jρ)`. The normally ordered pair density at delay `t ≥ 0`
is modelled by `Re Tr(J E(t) Jρ)`. The physical input is the photon-counting
regression rule, including unconditional evolution `E(t)` between the two
counts. Other emissions can occur in between. At zero delay the counted jump
has acted twice with no time for re-excitation.

## Key results

* `jump_eq` gives the photon reset map from the lowering operator.
* `g2_zero` and `g2_eq` give zero coincidence at zero delay and the
  population ratio at any delay, including off resonance.
* `g2_resonant` derives the entire resonance fluorescence correlation from
  the resonant Bloch equations. `g2_resonant_tendsto_one` gives its limit.

## Hypotheses

Use a single radiative transition with rate Γ and no other counted channel.
The regression rule defines the assumed pair density. It does not follow from
single-time state evolution alone. The ratio needs positive intensity.
The resonant formula uses stationary population `Ω²/(Γ²+2Ω²)`, real nonzero
drive Ω and the Bloch equations from a ground-state start. The zero-delay
statement needs only identity evolution at zero time.

### `PhyslibQuantumOptics.Fluorescence.State`

Matrix in the basis `(ground, excited)`. A jump can leave it unnormalised.

```lean
abbrev PhyslibQuantumOptics.Fluorescence.State : Type
```

Definition:

```lean
abbrev State := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumOptics.Fluorescence.ground`

The ground-state projector.

```lean
def PhyslibQuantumOptics.Fluorescence.ground : PhyslibQuantumOptics.Fluorescence.State
```

Definition:

```lean
def ground : State := !![1, 0; 0, 0]
```

### `PhyslibQuantumOptics.Fluorescence.lowering`

The jump operator `√Γ |g⟩⟨e|`.

```lean
def PhyslibQuantumOptics.Fluorescence.lowering (Γ : ℝ) : PhyslibQuantumOptics.Fluorescence.State
```

Definition:

```lean
def lowering (Γ : ℝ) : State := !![0, (Real.sqrt Γ : ℂ); 0, 0]
```

### `PhyslibQuantumOptics.Fluorescence.jump`

Unnormalised state immediately after counting a photon.

```lean
def PhyslibQuantumOptics.Fluorescence.jump (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State) :
  PhyslibQuantumOptics.Fluorescence.State
```

Definition:

```lean
def jump (Γ : ℝ) (ρ : State) : State := (Γ * ρ 1 1 : ℂ) • ground
```

### `PhyslibQuantumOptics.Fluorescence.rate`

Single photon count rate.

```lean
def PhyslibQuantumOptics.Fluorescence.rate (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State) : ℝ
```

Definition:

```lean
def rate (Γ : ℝ) (ρ : State) : ℝ := (jump Γ ρ).trace.re
```

### `PhyslibQuantumOptics.Fluorescence.g2`

Ideal normalised second-order correlation under photon-counting
regression. For a stationary input with positive intensity, the denominator
is the product of the two single rates.

```lean
def PhyslibQuantumOptics.Fluorescence.g2 (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State)
  (E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State)
  (t : ℝ) : ℝ
```

Definition:

```lean
def g2 (Γ : ℝ) (ρ : State) (E : ℝ → State → State) (t : ℝ) : ℝ :=
  (jump Γ (E t (jump Γ ρ))).trace.re / (jump Γ ρ).trace.re ^ 2
```

### `PhyslibQuantumOptics.Fluorescence.jump_eq`

Applying the lowering operator on both sides resets the atom to the
ground state, weighted by the instantaneous emission rate.

```lean
theorem PhyslibQuantumOptics.Fluorescence.jump_eq {Γ : ℝ} (hΓ : 0 ≤ Γ)
  (ρ : PhyslibQuantumOptics.Fluorescence.State) :
  PhyslibQuantumOptics.Fluorescence.lowering Γ * ρ *
      Matrix.conjTranspose (PhyslibQuantumOptics.Fluorescence.lowering Γ) =
    PhyslibQuantumOptics.Fluorescence.jump Γ ρ
```

Hypotheses:

- `hΓ : 0 ≤ Γ`

### `PhyslibQuantumOptics.Fluorescence.rate_eq`

Count rate equals spontaneous decay rate times excited population.

```lean
theorem PhyslibQuantumOptics.Fluorescence.rate_eq (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State) :
  PhyslibQuantumOptics.Fluorescence.rate Γ ρ = Γ * (ρ 1 1).re
```

### `PhyslibQuantumOptics.Fluorescence.jump_jump`

Two successive emissions with no intervening evolution have zero weight.

```lean
theorem PhyslibQuantumOptics.Fluorescence.jump_jump (Γ : ℝ) (ρ : PhyslibQuantumOptics.Fluorescence.State) :
  PhyslibQuantumOptics.Fluorescence.jump Γ (PhyslibQuantumOptics.Fluorescence.jump Γ ρ) = 0
```

### `PhyslibQuantumOptics.Fluorescence.g2_zero`

**Photon antibunching at zero delay.** The physical interpretation
requires nonzero intensity. The unnormalised numerator already vanishes.

```lean
theorem PhyslibQuantumOptics.Fluorescence.g2_zero {Γ : ℝ} {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  (h0 : ∀ (A : PhyslibQuantumOptics.Fluorescence.State), E 0 A = A) :
  PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E 0 = 0
```

Hypotheses:

- `h0 : ∀ (A : PhyslibQuantumOptics.Fluorescence.State), E 0 A = A`

### `PhyslibQuantumOptics.Fluorescence.g2_eq`

Reset and homogeneity turn the ordered pair density into the
population at delay `t` divided by the stationary population.

```lean
theorem PhyslibQuantumOptics.Fluorescence.g2_eq {Γ : ℝ} {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  (hΓ : 0 < Γ) (hp : 0 < (ρ 1 1).re) (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t =
    (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re / (ρ 1 1).re
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : 0 < (ρ 1 1).re`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`

### `PhyslibQuantumOptics.Fluorescence.g2_resonant`

**Resonance fluorescence.** With nonzero drive the measured ideal
correlation is exactly the damped Bloch recovery curve.

```lean
theorem PhyslibQuantumOptics.Fluorescence.g2_resonant {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {y : ℝ → ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2))
  (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (h :
    PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
      (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y)
  (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E t = PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y`

### `PhyslibQuantumOptics.Fluorescence.g2_resonant_tendsto_one`

At large delay the ordered pair density returns to the squared single rate.

```lean
theorem PhyslibQuantumOptics.Fluorescence.g2_resonant_tendsto_one {Γ Ω : ℝ}
  {ρ : PhyslibQuantumOptics.Fluorescence.State}
  {E : ℝ → PhyslibQuantumOptics.Fluorescence.State → PhyslibQuantumOptics.Fluorescence.State}
  {y : ℝ → ℝ} (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2))
  (hi : (ρ 1 1).im = 0)
  (hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A)
  (h :
    PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
      (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y) :
  Filter.Tendsto (PhyslibQuantumOptics.Fluorescence.g2 Γ ρ E) Filter.atTop (nhds 1)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hΩ : Ω ≠ 0`
- `hp : (ρ 1 1).re = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)`
- `hi : (ρ 1 1).im = 0`
- `hE : ∀ (t : ℝ) (c : ℂ) (A : PhyslibQuantumOptics.Fluorescence.State), E t (c • A) = c • E t A`
- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω (fun t => (E t PhyslibQuantumOptics.Fluorescence.ground 1 1).re) y`
