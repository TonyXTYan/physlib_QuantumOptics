# The full Bell table from a pair of two-mode photons

Module `PhyslibQuantumOptics.Sources.BellPhotons`, source [`PhyslibQuantumOptics/Sources/BellPhotons.lean`](../../../PhyslibQuantumOptics/Sources/BellPhotons.lean).

Each arm carries one photon in two modes. Each setting selects a lossless
beam splitter. Detection projects onto its two output ports, with port zero
designated positive. The joint probability is the squared amplitude of
the tensor product of the two unitaries acting on the input pair.

The construction `photons` uses any normalised pure pair state. It proves
the marginals are independent of the remote splitter. The later detector
channels act on these four outcomes without discarding any trial.

### `PhyslibQuantumOptics.Eberhard.first`

Apply only Alice's unitary, with the second photon's input port fixed.

```lean
def PhyslibQuantumOptics.Eberhard.first (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (A : PhyslibQuantumOptics.BeamSplitter) (i k : Fin 2) : ℂ
```

Definition:

```lean
def first (ψ : PairState) (A : BeamSplitter) (i k : Fin 2) : ℂ :=
  ((A.U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ fun j => ψ (j, k)) i
```

### `PhyslibQuantumOptics.Eberhard.second`

Apply only Bob's unitary, with the first photon's input port fixed.

```lean
def PhyslibQuantumOptics.Eberhard.second (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (B : PhyslibQuantumOptics.BeamSplitter) (j k : Fin 2) : ℂ
```

Definition:

```lean
def second (ψ : PairState) (B : BeamSplitter) (j k : Fin 2) : ℂ :=
  ((B.U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ fun i => ψ (k, i)) j
```

### `PhyslibQuantumOptics.Eberhard.alice_marginal`

Summing over Bob's two ports removes his unitary entirely.

```lean
theorem PhyslibQuantumOptics.Eberhard.alice_marginal (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (A B : PhyslibQuantumOptics.BeamSplitter) (i : Fin 2) :
  ∑ j, PhyslibQuantumMechanics.Bell.outProb (↑A.U) (↑B.U) ψ i j =
    ∑ k, Complex.normSq (PhyslibQuantumOptics.Eberhard.first ψ A i k)
```

### `PhyslibQuantumOptics.Eberhard.bob_marginal`

Summing over Alice's two ports removes her unitary entirely.

```lean
theorem PhyslibQuantumOptics.Eberhard.bob_marginal (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (A B : PhyslibQuantumOptics.BeamSplitter) (j : Fin 2) :
  ∑ i, PhyslibQuantumMechanics.Bell.outProb (↑A.U) (↑B.U) ψ i j =
    ∑ k, Complex.normSq (PhyslibQuantumOptics.Eberhard.second ψ B j k)
```

### `PhyslibQuantumOptics.Eberhard.photon_total`

For any input pair the weight of all four outputs equals the input weight.

```lean
theorem PhyslibQuantumOptics.Eberhard.photon_total (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (A B : PhyslibQuantumOptics.BeamSplitter) :
  ∑ i, ∑ j, PhyslibQuantumMechanics.Bell.outProb (↑A.U) (↑B.U) ψ i j = ∑ ij, Complex.normSq (ψ ij)
```

### `PhyslibQuantumOptics.Eberhard.port`

Port zero supplies the designated bit.

```lean
def PhyslibQuantumOptics.Eberhard.port (a : Bool) : Fin 2
```

Definition:

```lean
def port (a : Bool) : Fin 2 := if a then 0 else 1
```

### `PhyslibQuantumOptics.Eberhard.photons`

Projective measurement of a normalised pair. Both analysers may be
arbitrary functions of their own settings.

```lean
def PhyslibQuantumOptics.Eberhard.photons (ψ : PhyslibQuantumMechanics.Bell.PairState)
  (h : ∑ ij, Complex.normSq (ψ ij) = 1) (U V : Bool → PhyslibQuantumOptics.BeamSplitter) :
  PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def photons (h : ∑ ij, normSq (ψ ij) = 1) (U V : Bool → BeamSplitter) : Law where
  cell x y a b := outProb (U x).U (V y).U ψ (port a) (port b)
  nonneg _ _ _ _ := normSq_nonneg _
  total x y := by
    simp_rw [sum_port]
    rw [sum_port (fun i => ∑ j, outProb (U x).U (V y).U ψ i j), photon_total, h]
  alice x := ∑ k, normSq (first ψ (U x) 0 k)
  bob y := ∑ k, normSq (second ψ (V y) 0 k)
  left x y := by
    rw [sum_port]
    exact alice_marginal ψ (U x) (V y) 0
  right x y := by
    rw [sum_port (fun i => outProb (U x).U (V y).U ψ i (port true))]
    exact bob_marginal ψ (U x) (V y) 0
```
