# Remote-spin signal and packet mismatch

Module `PhyslibQuantumOptics.Sources.RemoteSignal`, source [`PhyslibQuantumOptics/Sources/RemoteSignal.lean`](../../../PhyslibQuantumOptics/Sources/RemoteSignal.lean).

The atom and field measurements act on separate factors. Contracting
the atomic amplitudes first is a calculation of their joint law. The
optical herald occurs before either atomic basis is chosen.

* `spin_joint` derives arbitrary-axis probabilities and `quarter`
  sums all four atomic outcomes to obtain the probability of a flag.
* `signal_fidelity` gives the conditional overlap with Φ⁺.
* `realise` constructs normalised two-mode wave packets for every
  allowed squared overlap, including the two endpoints.

### `PhyslibQuantumOptics.Remote.spin`

Joint weight for a remote spin outcome and an accepted central
coincidence. The atom rotations do not depend on the unresolved modes.

```lean
def PhyslibQuantumOptics.Remote.spin.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (U V : PhyslibQuantumMechanics.Circuit.Gate) (a b : Bool) : ℝ
```

Definition:

```lean
def spin (U V : Gate) (a b : Bool) : ℝ :=
  weight f g (U (index a) 0 * V (index b) 0) (U (index a) 1 * V (index b) 1)
```

### `PhyslibQuantumOptics.Remote.projected`

```lean
theorem PhyslibQuantumOptics.Remote.projected.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (U V : PhyslibQuantumMechanics.Circuit.Gate) (a b : Bool) :
  PhyslibQuantumOptics.Remote.spin f g U V a b =
    ((PhyslibQuantumMechanics.Circuit.row U a).d₀ * (PhyslibQuantumMechanics.Circuit.row V b).d₀ +
          (PhyslibQuantumMechanics.Circuit.row U a).d₁ *
            (PhyslibQuantumMechanics.Circuit.row V b).d₁ +
        2 * PhyslibQuantumOptics.Remote.overlapSq f g *
          ((PhyslibQuantumMechanics.Circuit.row U a).cross *
              (PhyslibQuantumMechanics.Circuit.row V b).cross).re) /
      8
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.spin_joint`

The accepted state retains its Z correlation. The squared mode
overlap controls the transverse part only.

```lean
theorem PhyslibQuantumOptics.Remote.spin_joint.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (θ p η q : ℝ) (a b : Bool) :
  PhyslibQuantumOptics.Remote.spin f g (PhyslibQuantumMechanics.Circuit.analyser θ p)
      (PhyslibQuantumMechanics.Circuit.analyser η q) a b =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (Real.cos θ * Real.cos η +
            PhyslibQuantumOptics.Remote.overlapSq f g * Real.sin θ * Real.sin η *
              Real.cos (p + q))) /
      16
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.quarter`

All atomic outcomes sum to the same herald probability, regardless
of mismatch and the later choices of analysers.

```lean
theorem PhyslibQuantumOptics.Remote.quarter.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (θ p η q : ℝ) :
  ∑ a,
      ∑ b,
        PhyslibQuantumOptics.Remote.spin f g (PhyslibQuantumMechanics.Circuit.analyser θ p)
          (PhyslibQuantumMechanics.Circuit.analyser η q) a b =
    1 / 4
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.signal_fidelity`

Conditional probability to pass the Φ⁺ test given a genuine herald.

```lean
theorem PhyslibQuantumOptics.Remote.signal_fidelity.{u_1} {ι : Type u_1} [Fintype ι]
  (f g : EuclideanSpace ℂ ι) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
  have s := ↑(√2 / 2);
  PhyslibQuantumOptics.Remote.weight f g s s / (1 / 4) =
    (1 + PhyslibQuantumOptics.Remote.overlapSq f g) / 2
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.equator`

Restriction to equatorial spins, with no latent spin output rejected.

```lean
theorem PhyslibQuantumOptics.Remote.equator.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (p q : ℝ) (a b : Bool) :
  PhyslibQuantumOptics.Remote.spin f g (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) p)
        (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) q) a b /
      (1 / 4) =
    PhyslibQuantumMechanics.AtomicBell.fair
      (PhyslibQuantumOptics.Remote.overlapSq f g * Real.cos (p + q))
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b)
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.overlap_mem`

```lean
theorem PhyslibQuantumOptics.Remote.overlap_mem.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) : PhyslibQuantumOptics.Remote.overlapSq f g ∈ Set.Icc 0 1
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.realise`

A basis of two orthogonal modes suffices to realise any mismatch.

```lean
theorem PhyslibQuantumOptics.Remote.realise (m : ↑(Set.Icc 0 1)) :
  ∃ f g, ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ PhyslibQuantumOptics.Remote.overlapSq f g = ↑m
```
