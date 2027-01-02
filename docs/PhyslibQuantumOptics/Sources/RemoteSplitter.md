# Two matter–photon links at a central splitter

Module `PhyslibQuantumOptics.Sources.RemoteSplitter`, source [`PhyslibQuantumOptics/Sources/RemoteSplitter.lean`](../../../PhyslibQuantumOptics/Sources/RemoteSplitter.lean).

Alice emits (|0,H⟩ + |1,V⟩)/√2 and Bob emits (|0,V⟩ − |1,H⟩)/√2.
The latter convention implements the fixed local correction for a
singlet herald. The photons occupy independent unit wave packets f and g,
each independent of its own polarisation. There is one photon per arm.
The central detector accepts one photon in each output port of a
balanced splitter, with opposite polarisations in either order.

* `opposite` restricts the joint atomic and optical amplitude to the
  accepted polarisation sector. The splitter preserves this sector.
* `joint` traces both wave packets with the two-photon interference law.
  The atomic effect is any bra with entries u and v on |00⟩ and |11⟩.
* `bell_weight` gives the joint probability of this herald and a Φ⁺
  test of the remote atoms. Neither transmission loss nor accidental
  heralds are included here.

### `PhyslibQuantumOptics.Remote.histories`

H is false and V is true. The product wave packet keeps its amplitude
when the two polarisation choices are distinguished. The common factor
1/2 of the two links is restored in `weight`.

```lean
def PhyslibQuantumOptics.Remote.histories.{u_1} {ι : Type u_1} (f g : EuclideanSpace ℂ ι) (u v : ℂ)
  (x y : Bool × ι) : ℂ
```

Definition:

```lean
def histories (u v : ℂ) (x y : Bool × ι) : ℂ :=
  (if x.1 = y.1 then 0 else if x.1 then -v else u) * (f x.2 * g y.2)
```

### `PhyslibQuantumOptics.Remote.input`

Contract the atomic indices of the two matter–photon links with a
test bra M. The initial two-link state has the same scale for all four
pairs of photon polarisations.

```lean
def PhyslibQuantumOptics.Remote.input.{u_1} {ι : Type u_1} (f g : EuclideanSpace ℂ ι)
  (M : Bool → Bool → ℂ) (x y : Bool × ι) : ℂ
```

Definition:

```lean
def input (M : Bool → Bool → ℂ) (x y : Bool × ι) : ℂ :=
  (if y.1 then 1 else -1) * M x.1 (!y.1) * (f x.2 * g y.2) / 2
```

### `PhyslibQuantumOptics.Remote.opposite`

```lean
theorem PhyslibQuantumOptics.Remote.opposite.{u_1} {ι : Type u_1} (f g : EuclideanSpace ℂ ι)
  (M : Bool → Bool → ℂ) (x y : Bool × ι) :
  (if x.1 = y.1 then 0 else PhyslibQuantumOptics.Remote.input f g M x y) =
    PhyslibQuantumOptics.Remote.histories f g (M false false) (M true true) x y / 2
```

### `PhyslibQuantumOptics.Remote.preserves`

Selecting the opposite-polarisation sector before the splitter
agrees with testing the two output labels after it.

```lean
theorem PhyslibQuantumOptics.Remote.preserves.{u_1} {ι : Type u_1} (f g : EuclideanSpace ℂ ι)
  (M : Bool → Bool → ℂ) (a b : Fin 2) (x y : Bool × ι) :
  PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
        (PhyslibQuantumOptics.inputState
          (PhyslibQuantumOptics.Remote.histories f g (M false false) (M true true)))
        (a, x) (b, y) /
      2 =
    if x.1 = y.1 then 0
    else
      PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
        (PhyslibQuantumOptics.inputState (PhyslibQuantumOptics.Remote.input f g M)) (a, x) (b, y)
```

### `PhyslibQuantumOptics.Remote.weight`

Joint weight of the accepted optical event and the atomic bra. This is
a probability for unit packets and a normalised bra.
The common scale is squared, and both output orderings are retained.

```lean
def PhyslibQuantumOptics.Remote.weight.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (u v : ℂ) : ℝ
```

Definition:

```lean
def weight (u v : ℂ) : ℝ :=
  coincProb (twoPhotonOut balanced (inputState (histories f g u v))) / 4
```

### `PhyslibQuantumOptics.Remote.overlapSq`

The squared wave-packet overlap, also the visibility of the
two-photon interference dip for equal polarisations.

```lean
def PhyslibQuantumOptics.Remote.overlapSq.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι) :
  ℝ
```

Definition:

```lean
def overlapSq : ℝ := ‖inner ℂ f g‖ ^ 2
```

### `PhyslibQuantumOptics.Remote.joint`

```lean
theorem PhyslibQuantumOptics.Remote.joint.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (u v : ℂ) :
  PhyslibQuantumOptics.Remote.weight f g u v =
    (Complex.normSq u + Complex.normSq v +
        2 * PhyslibQuantumOptics.Remote.overlapSq f g * (u * (starRingEnd ℂ) v).re) /
      8
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`

### `PhyslibQuantumOptics.Remote.bell_weight`

The Φ⁺ ket has equal real coefficients on the two accepted
histories. The joint weight equals fidelity times herald probability.

```lean
theorem PhyslibQuantumOptics.Remote.bell_weight.{u_1} {ι : Type u_1} [Fintype ι] (f g : EuclideanSpace ℂ ι)
  (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
  have s := ↑(√2 / 2);
  PhyslibQuantumOptics.Remote.weight f g s s = (1 + PhyslibQuantumOptics.Remote.overlapSq f g) / 8
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`
