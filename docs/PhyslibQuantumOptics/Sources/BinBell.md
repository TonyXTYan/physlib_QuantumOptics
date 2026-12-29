# Deterministic analysis of time and frequency bins

Module `PhyslibQuantumOptics.Sources.BinBell`, source [`PhyslibQuantumOptics/Sources/BinBell.lean`](../../../PhyslibQuantumOptics/Sources/BinBell.lean).

A coherent pair occupies early–early and late–late, or low–high and
high–low, with equal real amplitudes. In the time experiment switches
route the pulses into separate arms and delay the early pulse by the bin
spacing. In the frequency experiment a driven converter couples the two
frequencies. Its conversion phases have opposite signs. We assume the
stated lossless two-mode transformations, perfect overlap on recombination
and no coupling to other modes. No central-peak filter is used.

* `time_path` and `frequency_path` identify all the cells, with opposite
  phase conventions on Bob.
* `time_win` and `frequency_win` include white replacement, symmetric routing
  errors and imperfect threshold counters. A designated output click counts
  even on a double click. All other records, including misses, give false.

### `PhyslibQuantumOptics.PhotonCHSH.Bins.recombine`

In the synchronised arms, apply phase α to the late bin relative
to the delayed early bin and mix on a balanced splitter.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Bins.recombine (α : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def recombine (α : ℝ) : BeamSplitter := cascade balanced (delay α)
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.converter`

Balanced frequency conversion with drive phase α in a convention
where the upper frequency has a minus sign on transmission.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Bins.converter (α : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def converter (α : ℝ) : BeamSplitter := cascade (delay (-α)) (recombine α)
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.converter_matrix`

The two conversion amplitudes carry conjugate phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.converter_matrix (α : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.Bins.converter α).U =
    (↑√2)⁻¹ • !![1, PhyslibQuantumMechanics.Bragg.ph α; PhyslibQuantumMechanics.Bragg.ph (-α), -1]
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.time`

An early–early plus late–late pair with deterministic routing.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Bins.time (A B : Bool → ℝ) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def time (A B : Bool → ℝ) : Law :=
  bell .phiPlus (fun x => recombine (A x)) (fun y => recombine (B y))
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.frequency`

A low–high plus high–low pair analysed by driven mode conversion.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Bins.frequency (A B : Bool → ℝ) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def frequency (A B : Bool → ℝ) : Law :=
  bell .psiPlus (fun x => converter (A x)) (fun y => converter (B y))
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.time_joint`

Interference of the two equal-bin histories gives the sum of phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.time_joint (α β : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb (↑(PhyslibQuantumOptics.PhotonCHSH.Bins.recombine α).U)
      (↑(PhyslibQuantumOptics.PhotonCHSH.Bins.recombine β).U)
      (PhyslibQuantumOptics.PhotonCHSH.pair PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus) 0 0 =
    (1 + Real.cos (α + β)) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_joint`

For opposite bins the output amplitude has an irrelevant common
phase and the coincidence probability depends on the difference.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_joint (α β : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb (↑(PhyslibQuantumOptics.PhotonCHSH.Bins.converter α).U)
      (↑(PhyslibQuantumOptics.PhotonCHSH.Bins.converter β).U)
      (PhyslibQuantumOptics.PhotonCHSH.pair PhyslibQuantumOptics.PhotonCHSH.Kind.psiPlus) 0 0 =
    (1 + Real.cos (α - β)) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.time_path`

All sixteen cells of the time-bin experiment agree with the path table.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.time_path (A B : Bool → ℝ) :
  (PhyslibQuantumOptics.PhotonCHSH.Bins.time A B).cell =
    (PhyslibQuantumOptics.PhotonCHSH.path A B).cell
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_path`

Reverse Bob's drive phase for a pair in opposite frequency bins.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_path (A B : Bool → ℝ) :
  (PhyslibQuantumOptics.PhotonCHSH.Bins.frequency A (-B)).cell =
    (PhyslibQuantumOptics.PhotonCHSH.path A B).cell
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.optimum`

Both experiments reach the upper bound on the signed CHSH score.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.optimum :
  PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumOptics.PhotonCHSH.Bins.time PhyslibQuantumOptics.PhotonCHSH.phaseA
            PhyslibQuantumOptics.PhotonCHSH.phaseB).cell
        false false =
      2 * √2 ∧
    PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumOptics.PhotonCHSH.Bins.frequency PhyslibQuantumOptics.PhotonCHSH.phaseA
              (-PhyslibQuantumOptics.PhotonCHSH.phaseB)).cell
          false false =
        2 * √2 ∧
      ∀ (A B : Bool → ℝ),
        |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.Bins.time A B).cell
                false false| ≤
            2 * √2 ∧
          |PhyslibQuantumMechanics.Fine.score
                (PhyslibQuantumOptics.PhotonCHSH.Bins.frequency A B).cell false false| ≤
            2 * √2
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.time_local_iff`

The all-trial recorded time-bin law has the same sharp locality
threshold as the path experiment.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.time_local_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  (∀ (A B : Bool → ℝ), (s.recorded (PhyslibQuantumOptics.PhotonCHSH.Bins.time A B)).IsLocal) ↔
    |PhyslibQuantumOptics.PhotonCHSH.bias s.A * PhyslibQuantumOptics.PhotonCHSH.bias s.B| +
        √2 * s.contrast ≤
      1
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_local_iff`

The same criterion holds with independently set converter phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_local_iff
  (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  (∀ (A B : Bool → ℝ), (s.recorded (PhyslibQuantumOptics.PhotonCHSH.Bins.frequency A B)).IsLocal) ↔
    |PhyslibQuantumOptics.PhotonCHSH.bias s.A * PhyslibQuantumOptics.PhotonCHSH.bias s.B| +
        √2 * s.contrast ≤
      1
```

### `PhyslibQuantumOptics.PhotonCHSH.Bins.time_win`

One pair per herald, with the visibility and detector parameters
of `design` and at most 20 and 30 milliradians of differential phase error.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.time_win (a b : Bool → ℝ) (ha : ∀ (x : Bool), |a x| ≤ 2e-2)
  (hb : ∀ (y : Bool), |b y| ≤ 3e-2) :
  0.81 ≤
    (PhyslibQuantumOptics.PhotonCHSH.design.recorded
        (PhyslibQuantumOptics.PhotonCHSH.Bins.time (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
          (PhyslibQuantumOptics.PhotonCHSH.phaseB + b))).winProb
```

Hypotheses:

- `ha : ∀ (x : Bool), |a x| ≤ 2e-2`
- `hb : ∀ (y : Bool), |b y| ≤ 3e-2`

### `PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_win`

The same detector and phase budgets for frequency conversion.
The sign convention reverses both Bob's target phase and his offset.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Bins.frequency_win (a b : Bool → ℝ)
  (ha : ∀ (x : Bool), |a x| ≤ 2e-2) (hb : ∀ (y : Bool), |b y| ≤ 3e-2) :
  0.81 ≤
    (PhyslibQuantumOptics.PhotonCHSH.design.recorded
        (PhyslibQuantumOptics.PhotonCHSH.Bins.frequency (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
          (-(PhyslibQuantumOptics.PhotonCHSH.phaseB + b)))).winProb
```

Hypotheses:

- `ha : ∀ (x : Bool), |a x| ≤ 2e-2`
- `hb : ∀ (y : Bool), |b y| ≤ 3e-2`
