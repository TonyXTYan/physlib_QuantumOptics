# Path Bell pairs in two Mach–Zehnder interferometers

Module `PhyslibQuantumOptics.Sources.PathBell`, source [`PhyslibQuantumOptics/Sources/PathBell.lean`](../../../PhyslibQuantumOptics/Sources/PathBell.lean).

A photon in a superposition of two paths enters each balanced
interferometer. Between its two splitters the second path acquires a
phase. The input pair is Φ⁺ and every output pair is retained.
There is no arrival-time selection.

* `path_cell` derives the complete Born table from both interferometers.
* `path_attains` and `path_bound` give the optimal CHSH score.
* `path_linear` and `path_momentum` match all cells after changing the
  analyser angles or interchanging Bob's ports.

Each optical path is a single mode. The two paths overlap perfectly
at recombination and the splitters have the real Hadamard convention.

### `PhyslibQuantumOptics.PhotonCHSH.interferometer`

A balanced splitter, a differential phase and a second balanced splitter.

```lean
def PhyslibQuantumOptics.PhotonCHSH.interferometer (α : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def interferometer (α : ℝ) : BeamSplitter := cascade balanced (cascade (delay α) balanced)
```

### `PhyslibQuantumOptics.PhotonCHSH.interferometer_matrix`

The two amplitudes at each exit are the sum and difference of the two arms.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.interferometer_matrix (α : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.interferometer α).U =
    !![(1 + PhyslibQuantumMechanics.Bragg.ph α) / 2, (1 - PhyslibQuantumMechanics.Bragg.ph α) / 2;
      (1 - PhyslibQuantumMechanics.Bragg.ph α) / 2, (1 + PhyslibQuantumMechanics.Bragg.ph α) / 2]
```

### `PhyslibQuantumOptics.PhotonCHSH.path`

The input Φ⁺ has equal amplitudes for paths 00 and 11.

```lean
def PhyslibQuantumOptics.PhotonCHSH.path (A B : Bool → ℝ) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def path (A B : Bool → ℝ) : Law :=
  bell .phiPlus (fun x => interferometer (A x)) (fun y => interferometer (B y))
```

### `PhyslibQuantumOptics.PhotonCHSH.path_joint`

Joint probability at port zero from the sum of the two path amplitudes.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_joint (α β : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb (↑(PhyslibQuantumOptics.PhotonCHSH.interferometer α).U)
      (↑(PhyslibQuantumOptics.PhotonCHSH.interferometer β).U)
      (PhyslibQuantumOptics.PhotonCHSH.pair PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus) 0 0 =
    (1 + Real.cos (α + β)) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.path_cell`

All four probabilities for the two chosen interferometer phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_cell (A B : Bool → ℝ) (x y a b : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.path A B).cell x y a b =
    (1 + (if a = b then 1 else -1) * Real.cos (A x + B y)) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.path_corr`

The path parity expectation is the cosine of the sum of phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_corr (A B : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.PhotonCHSH.path A B).cell x y =
    Real.cos (A x + B y)
```

### `PhyslibQuantumOptics.PhotonCHSH.path_score`

The signed path score is the CHSH combination of the four cosines.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_score (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.path A B).cell false false =
    PhyslibQuantumOptics.PhotonCHSH.phaseScore A B
```

### `PhyslibQuantumOptics.PhotonCHSH.path_bound`

The absolute score is bounded by 2√2 for every phase choice.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_bound (A B : Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.path A B).cell false false| ≤
    2 * √2
```

### `PhyslibQuantumOptics.PhotonCHSH.path_attains`

The two quadrature pairs with a relative π/4 shift attain 2√2.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_attains :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.PhotonCHSH.path PhyslibQuantumOptics.PhotonCHSH.phaseA
          PhyslibQuantumOptics.PhotonCHSH.phaseB).cell
      false false =
    2 * √2
```

### `PhyslibQuantumOptics.PhotonCHSH.path_linear`

Φ⁺ in H,V has the same law with half-angles and reversed orientation on Bob.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_linear (A B : Bool → ℝ) :
  (PhyslibQuantumOptics.PhotonCHSH.path A B).cell =
    (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
        (fun x => A x / 2) fun y => -B y / 2).cell
```

### `PhyslibQuantumOptics.PhotonCHSH.path_momentum`

Identical probabilities for the momentum state and ideal Bragg pulses
after including the input phase in Bob's setting and swapping his ports.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_momentum (A B : Bool → ℝ) (δ : ℝ) (x y a b : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.path A B).cell x y a b =
    PhyslibQuantumMechanics.Bell.outProb (PhyslibQuantumMechanics.Bragg.splitter (A x))
      (PhyslibQuantumMechanics.Bragg.splitter (B y + δ))
      (PhyslibQuantumMechanics.Bell.momentumPair δ) (PhyslibQuantumOptics.Eberhard.port a)
      (PhyslibQuantumOptics.Eberhard.port !b)
```
