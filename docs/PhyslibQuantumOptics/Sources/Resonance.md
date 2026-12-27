# The return of a two-level atom to its steady population

Module `PhyslibQuantumOptics.Sources.Resonance`, source [`PhyslibQuantumOptics/Sources/Resonance.lean`](../../../PhyslibQuantumOptics/Sources/Resonance.lean).

## Overview

An emitted photon leaves the atom in the ground state. Under a resonant drive the
excited population starts with zero slope. It rises monotonically at weak drive
and overshoots its steady value at strong drive. The dividing line occurs
when the magnitude of the Rabi frequency is a quarter of the linewidth.

The optical Bloch equations couple the population `p` to a real coherence `y`.
Solving them together also fixes the normalisation of the fluorescence
correlation. The two elementary functions below describe the motion after
factoring out the decay at rate `3Γ/4`. They stay well defined at critical damping.

## Key results

* `resonant_solution` and `Resonant.unique` give existence and uniqueness.
* `Resonant.population` gives the steady population times `curve`.
* `curve_monotone` covers weak and critical drive.
* `curve_half_cycle` evaluates the overshoot at strong drive.

## Hypotheses

Use the two-level optical Bloch equations on resonance, with constant real Rabi
frequency Ω, positive spontaneous decay rate Γ and no other dephasing. Here
`ρ_ge = (x + i y) / 2` in ground, excited order. The equations on the full real
line select a smooth continuation through time zero. Only nonnegative delays
are physical. The construction allows a drive of zero, but normalising the
photon counts requires nonzero drive.

### `PhyslibQuantumOptics.Fluorescence.Resonant`

The two resonant Bloch equations after a reset to the ground state.

```lean
def PhyslibQuantumOptics.Fluorescence.Resonant (Γ Ω : ℝ) (p y : ℝ → ℝ) : Prop
```

Definition:

```lean
def Resonant (Γ Ω : ℝ) (p y : ℝ → ℝ) : Prop :=
  p 0 = 0 ∧ y 0 = 0 ∧
    (∀ t, HasDerivAt p (Ω * y t / 2 - Γ * p t) t) ∧
    ∀ t, HasDerivAt y (Ω * (1 - 2 * p t) - Γ * y t / 2) t
```

### `PhyslibQuantumOptics.Fluorescence.cosine`

Oscillation with initial value one and zero initial slope for squared frequency `s`.

```lean
def PhyslibQuantumOptics.Fluorescence.cosine (s t : ℝ) : ℝ
```

Definition:

```lean
def cosine (s t : ℝ) : ℝ :=
  if 0 < s then cos (√s * t)
  else if s = 0 then 1 else cosh (√(-s) * t)
```

### `PhyslibQuantumOptics.Fluorescence.sine`

Oscillation with initial value zero and unit initial slope for squared frequency `s`.

```lean
def PhyslibQuantumOptics.Fluorescence.sine (s t : ℝ) : ℝ
```

Definition:

```lean
def sine (s t : ℝ) : ℝ :=
  if 0 < s then sin (√s * t) / √s
  else if s = 0 then t else sinh (√(-s) * t) / √(-s)
```

### `PhyslibQuantumOptics.Fluorescence.curve`

Excited population as a fraction of its steady value for nonzero drive,
extended to zero drive by the weak-drive formula.

```lean
def PhyslibQuantumOptics.Fluorescence.curve (Γ Ω t : ℝ) : ℝ
```

Definition:

```lean
def curve (Γ Ω t : ℝ) : ℝ :=
  1 - exp (-(3 * Γ / 4) * t) *
    (cosine (Ω ^ 2 - Γ ^ 2 / 16) t + 3 * Γ / 4 * sine (Ω ^ 2 - Γ ^ 2 / 16) t)
```

### `PhyslibQuantumOptics.Fluorescence.transient`

The transient in the coherence. Its product with `Ω² + Γ²/2` is the slope of `curve`.

```lean
def PhyslibQuantumOptics.Fluorescence.transient (Γ Ω t : ℝ) : ℝ
```

Definition:

```lean
def transient (Γ Ω t : ℝ) : ℝ :=
  exp (-(3 * Γ / 4) * t) * sine (Ω ^ 2 - Γ ^ 2 / 16) t
```

### `PhyslibQuantumOptics.Fluorescence.curve_zero`

The ground-state start gives zero normalised intensity at zero delay.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_zero (Γ Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.curve Γ Ω 0 = 0
```

### `PhyslibQuantumOptics.Fluorescence.transient_zero`

The transient starts at zero.

```lean
theorem PhyslibQuantumOptics.Fluorescence.transient_zero (Γ Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.transient Γ Ω 0 = 0
```

### `PhyslibQuantumOptics.Fluorescence.curve_deriv`

The initial slope vanishes at every drive strength.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_deriv (Γ Ω t : ℝ) :
  HasDerivAt (PhyslibQuantumOptics.Fluorescence.curve Γ Ω)
    ((Ω ^ 2 + Γ ^ 2 / 2) * PhyslibQuantumOptics.Fluorescence.transient Γ Ω t) t
```

### `PhyslibQuantumOptics.Fluorescence.transient_deriv`

The transient and the curve satisfy a first-order pair of equations.

```lean
theorem PhyslibQuantumOptics.Fluorescence.transient_deriv (Γ Ω t : ℝ) :
  HasDerivAt (PhyslibQuantumOptics.Fluorescence.transient Γ Ω)
    (1 - PhyslibQuantumOptics.Fluorescence.curve Γ Ω t -
      3 * Γ / 2 * PhyslibQuantumOptics.Fluorescence.transient Γ Ω t)
    t
```

### `PhyslibQuantumOptics.Fluorescence.resonant_solution`

The population and coherence after photon emission solve both Bloch equations.

```lean
theorem PhyslibQuantumOptics.Fluorescence.resonant_solution {Γ : ℝ} (hΓ : 0 < Γ) (Ω : ℝ) :
  PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω
    (fun t => Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) * PhyslibQuantumOptics.Fluorescence.curve Γ Ω t) fun t =>
    Ω * PhyslibQuantumOptics.Fluorescence.transient Γ Ω t +
      2 * Γ * Ω / (Γ ^ 2 + 2 * Ω ^ 2) * PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.Resonant.unique`

Both the population and the coherence are fixed by the initial data.
The square distance of two solutions decreases forward in time and grows
at most exponentially backwards.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Resonant.unique {Γ Ω : ℝ} {p y q z : ℝ → ℝ}
  (h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω p y)
  (k : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω q z) (hΓ : 0 < Γ) : p = q ∧ y = z
```

Hypotheses:

- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω p y`
- `k : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω q z`
- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.Resonant.population`

Excited population at delay `t`, including weak, critical and strong drive.

```lean
theorem PhyslibQuantumOptics.Fluorescence.Resonant.population {Γ Ω : ℝ} {p y : ℝ → ℝ}
  (h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω p y) (hΓ : 0 < Γ) (t : ℝ) :
  p t = Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) * PhyslibQuantumOptics.Fluorescence.curve Γ Ω t
```

Hypotheses:

- `h : PhyslibQuantumOptics.Fluorescence.Resonant Γ Ω p y`
- `hΓ : 0 < Γ`

### `PhyslibQuantumOptics.Fluorescence.curve_monotone`

Weak and critical drive give a monotone return to the steady population.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_monotone {Γ Ω : ℝ} (hΩ : Ω ^ 2 ≤ Γ ^ 2 / 16) :
  MonotoneOn (PhyslibQuantumOptics.Fluorescence.curve Γ Ω) (Set.Ici 0)
```

Hypotheses:

- `hΩ : Ω ^ 2 ≤ Γ ^ 2 / 16`

### `PhyslibQuantumOptics.Fluorescence.curve_critical`

At critical drive the oscillation factor reduces to a linear term.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_critical {Γ Ω : ℝ} (hΩ : Ω ^ 2 = Γ ^ 2 / 16) (t : ℝ) :
  PhyslibQuantumOptics.Fluorescence.curve Γ Ω t =
    1 - Real.exp (-(3 * Γ / 4) * t) * (1 + 3 * Γ / 4 * t)
```

Hypotheses:

- `hΩ : Ω ^ 2 = Γ ^ 2 / 16`

### `PhyslibQuantumOptics.Fluorescence.curve_half_cycle`

Strong drive gives an overshoot after half a damped Rabi cycle.

```lean
theorem PhyslibQuantumOptics.Fluorescence.curve_half_cycle {Γ Ω : ℝ} (hΩ : Γ ^ 2 / 16 < Ω ^ 2) :
  PhyslibQuantumOptics.Fluorescence.curve Γ Ω (Real.pi / √(Ω ^ 2 - Γ ^ 2 / 16)) =
    1 + Real.exp (-(3 * Γ / 4) * (Real.pi / √(Ω ^ 2 - Γ ^ 2 / 16)))
```

Hypotheses:

- `hΩ : Γ ^ 2 / 16 < Ω ^ 2`
