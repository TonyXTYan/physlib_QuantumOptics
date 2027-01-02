# Conditioning on a central herald before the settings

Module `PhyslibQuantumOptics.Sources.RemoteHerald`, source [`PhyslibQuantumOptics/Sources/RemoteHerald.lean`](../../../PhyslibQuantumOptics/Sources/RemoteHerald.lean).

Each optical arm is a polarisation-independent erasure channel.
Given both photons survive, the detector recognises both
opposite-polarisation coincidences at distinct ports and no other
pattern. If at least one photon is lost, a false flag can fire instead.
Such a flag is assumed to leave a maximally mixed atomic pair. The
model allows unequal efficiencies but no further source errors.

* `success` includes the genuine and accidental flags. Every flag is kept.
* `visible_eq` expresses dilution of the shared coherence by false flags.
* `herald_total` and `condition` derive the denominator and every
  conditional atomic cell from the joint experiment.
* `fidelity_eq` does the same for a Φ⁺ fidelity measurement.

### `PhyslibQuantumOptics.Remote.Setup`

Per-photon survival, accidental probability given erasure, and squared
wave-packet overlap. The positivity condition excludes a zero denominator.

```lean
structure PhyslibQuantumOptics.Remote.Setup : Type
```

Definition:

```lean
structure Setup where
  left : Set.Icc (0:ℝ) 1
  right : Set.Icc (0:ℝ) 1
  accidental : Set.Icc (0:ℝ) 1
  mode : Set.Icc (0:ℝ) 1
  live : 0 < left.val * right.val / 4 + (1 - left.val * right.val) * accidental.val
```

### `PhyslibQuantumOptics.Remote.Setup.survive`

Survival of both photons under independent transport.

```lean
def PhyslibQuantumOptics.Remote.Setup.survive (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def survive : ℝ := S.left.val * S.right.val
```

### `PhyslibQuantumOptics.Remote.Setup.signal`

Probability that one of the two genuine herald patterns occurs.

```lean
def PhyslibQuantumOptics.Remote.Setup.signal (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def signal : ℝ := S.survive / 4
```

### `PhyslibQuantumOptics.Remote.Setup.background`

Probability of an accidental herald per source attempt.

```lean
def PhyslibQuantumOptics.Remote.Setup.background (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def background : ℝ := (1 - S.survive) * S.accidental.val
```

### `PhyslibQuantumOptics.Remote.Setup.success`

Probability of the central flag, before either endpoint chooses.

```lean
def PhyslibQuantumOptics.Remote.Setup.success (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def success : ℝ := S.signal + S.background
```

### `PhyslibQuantumOptics.Remote.Setup.trueFraction`

Population fraction of flagged trials from a true coincidence.

```lean
def PhyslibQuantumOptics.Remote.Setup.trueFraction (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def trueFraction : ℝ := S.signal / S.success
```

### `PhyslibQuantumOptics.Remote.Setup.visibility`

Signed transverse correlation at equal zero azimuths.

```lean
def PhyslibQuantumOptics.Remote.Setup.visibility (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def visibility : ℝ := S.trueFraction * S.mode.val
```

### `PhyslibQuantumOptics.Remote.Setup.fidelity`

Probability that a Φ⁺ projection succeeds on the heralded pair.

```lean
def PhyslibQuantumOptics.Remote.Setup.fidelity (S : PhyslibQuantumOptics.Remote.Setup) : ℝ
```

Definition:

```lean
def fidelity : ℝ := S.trueFraction * ((1 + S.mode.val)/2) + (1 - S.trueFraction) / 4
```

### `PhyslibQuantumOptics.Remote.Setup.survive_mem`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.survive_mem (S : PhyslibQuantumOptics.Remote.Setup) :
  S.survive ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Remote.Setup.dark_nonneg`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.dark_nonneg (S : PhyslibQuantumOptics.Remote.Setup) :
  0 ≤ S.background
```

### `PhyslibQuantumOptics.Remote.Setup.success_mem`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.success_mem (S : PhyslibQuantumOptics.Remote.Setup) :
  S.success ∈ Set.Ioc 0 1
```

### `PhyslibQuantumOptics.Remote.Setup.trueFraction_mem`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.trueFraction_mem (S : PhyslibQuantumOptics.Remote.Setup) :
  S.trueFraction ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Remote.Setup.visibility_mem`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.visibility_mem (S : PhyslibQuantumOptics.Remote.Setup) :
  S.visibility ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Remote.Setup.visible_eq`

The visibility equals the mode factor without false heralds,
regardless of how unequal the efficiencies are.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.visible_eq (S : PhyslibQuantumOptics.Remote.Setup)
  (h : ↑S.accidental = 0) : S.visibility = ↑S.mode ∧ S.success = S.survive / 4
```

Hypotheses:

- `h : ↑S.accidental = 0`

### `PhyslibQuantumOptics.Remote.Setup.fidelity_visibility`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.fidelity_visibility (S : PhyslibQuantumOptics.Remote.Setup) :
  S.fidelity = (1 + S.trueFraction + 2 * S.visibility) / 4
```

### `PhyslibQuantumOptics.Remote.Setup.flagged`

Joint rate of the central flag and a rank-one spin projection,
with genuine rate w conditional on both photons reaching the station.

```lean
def PhyslibQuantumOptics.Remote.Setup.flagged (S : PhyslibQuantumOptics.Remote.Setup) (w : ℝ) : ℝ
```

Definition:

```lean
def flagged (w : ℝ) : ℝ := S.survive * w + S.background / 4
```

### `PhyslibQuantumOptics.Remote.Setup.herald_total`

Summing all spin projections gives the pre-choice flag probability.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.herald_total.{u_1} (S : PhyslibQuantumOptics.Remote.Setup)
  {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
  (θ p η q : ℝ) :
  ∑ a,
      ∑ b,
        S.flagged
          (PhyslibQuantumOptics.Remote.spin f g (PhyslibQuantumMechanics.Circuit.analyser θ p)
            (PhyslibQuantumMechanics.Circuit.analyser η q) a b) =
    S.success
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.Setup.fidelity_eq`

Conditional Φ⁺ probability including all accidental flags.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.fidelity_eq.{u_1} (S : PhyslibQuantumOptics.Remote.Setup)
  {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
  (hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode) :
  have s := ↑(√2 / 2);
  S.flagged (PhyslibQuantumOptics.Remote.weight f g s s) / S.success = S.fidelity
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`
- `hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode`

### `PhyslibQuantumOptics.Remote.Setup.condition`

Use equatorial rotations on every flagged trial. The mode mismatch
and loss terms combine into the observed visibility.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.condition.{u_1} (S : PhyslibQuantumOptics.Remote.Setup)
  {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
  (hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode) (p q : ℝ) (a b : Bool) :
  S.flagged
        (PhyslibQuantumOptics.Remote.spin f g
          (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) p)
          (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) q) a b) /
      S.success =
    PhyslibQuantumMechanics.AtomicBell.fair (S.visibility * Real.cos (p + q))
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b)
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`
- `hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode`
