# Polarisation Bell pairs and the four joint output probabilities

Module `PhyslibQuantumOptics.Sources.PolarisationBell`, source [`PhyslibQuantumOptics/Sources/PolarisationBell.lean`](../../../PhyslibQuantumOptics/Sources/PolarisationBell.lean).

The input basis is H,V. A half-wave plate at half the stated angle
precedes each fixed polarising splitter. Angles are in radians. Each
station calls its H output true and its V output false.

* `prepare_pair` obtains each state from the balanced Eberhard input
  by operations on Bob’s photon alone.
* `bell_cell` reduces all four cells of any lossless analysis of a
  Bell state to one coincidence probability.
* `linear_cell` gives the complete table for each of Φ⁺, Φ⁻, Ψ⁺ and Ψ⁻.
* `singlet_cell` gives the singlet table with correlation −cos 2(α − β).
* `linear_optimal` exhibits settings attaining 2√2 in absolute value
  and bounds the score at all other linear settings.

Each arm carries exactly one photon and both outputs are distinguished.
Readout errors can be applied afterwards to the full table.

### `PhyslibQuantumOptics.PhotonCHSH.Kind`

In order, (HH ± VV)/√2 and (HV ± VH)/√2.

```lean
inductive PhyslibQuantumOptics.PhotonCHSH.Kind : Type
```

Definition:

```lean
inductive Kind
  | phiPlus | phiMinus | psiPlus | psiMinus
  deriving DecidableEq
```

### `PhyslibQuantumOptics.PhotonCHSH.pair`

Amplitudes in the lab basis.

```lean
def PhyslibQuantumOptics.PhotonCHSH.pair (k : PhyslibQuantumOptics.PhotonCHSH.Kind) :
  PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def pair (k : Kind) : PairState := fun ij =>
  let w := (Real.sqrt 2 : ℂ)⁻¹
  match k with
  | .phiPlus => if ij.1 = ij.2 then w else 0
  | .phiMinus => if ij.1 = ij.2 then (if ij.1 = 0 then w else -w) else 0
  | .psiPlus => if ij.1 = ij.2 then 0 else w
  | .psiMinus => if ij.1 = ij.2 then 0 else (if ij.1 = 0 then w else -w)
```

### `PhyslibQuantumOptics.PhotonCHSH.prepare`

Local preparation on Bob's photon. The half-wave plate at zero
reverses the phase of V. The one at π/4 exchanges H and V.

```lean
def PhyslibQuantumOptics.PhotonCHSH.prepare :
  PhyslibQuantumOptics.PhotonCHSH.Kind → PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def prepare : Kind → BeamSplitter
  | .phiPlus => axes 0
  | .phiMinus => pbs 0
  | .psiPlus => pbs (pi / 2)
  | .psiMinus => cascade (pbs (pi / 2)) (pbs 0)
```

### `PhyslibQuantumOptics.PhotonCHSH.prepare_pair`

Beginning with the normalised Eberhard state at ratio one, the local
plates prepare each of the four Bell states. The entangled input itself
is assumed.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.prepare_pair (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (i j : Fin 2) :
  (↑(PhyslibQuantumOptics.PhotonCHSH.prepare k).U).mulVec
      (fun t => PhyslibQuantumOptics.Eberhard.state 1 (i, t)) j =
    PhyslibQuantumOptics.PhotonCHSH.pair k (i, j)
```

### `PhyslibQuantumOptics.PhotonCHSH.pair_total`

Each Bell input has total squared norm one.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.pair_total (k : PhyslibQuantumOptics.PhotonCHSH.Kind) :
  ∑ ij, Complex.normSq (PhyslibQuantumOptics.PhotonCHSH.pair k ij) = 1
```

### `PhyslibQuantumOptics.PhotonCHSH.bell`

Arbitrary lossless analysers on the two arms of the pair.

```lean
def PhyslibQuantumOptics.PhotonCHSH.bell (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (U V : Bool → PhyslibQuantumOptics.BeamSplitter) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def bell (k : Kind) (U V : Bool → BeamSplitter) : Law :=
  photons (pair k) (pair_total k) U V
```

### `PhyslibQuantumOptics.PhotonCHSH.marginals`

Every local analyser gives a fair bit, including complex analysers.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.marginals (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (U V : Bool → PhyslibQuantumOptics.BeamSplitter) (x y : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.bell k U V).alice x = 1 / 2 ∧
    (PhyslibQuantumOptics.PhotonCHSH.bell k U V).bob y = 1 / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.bell_cell`

A coincidence and two uniform marginals determine the entire table.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.bell_cell (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (U V : Bool → PhyslibQuantumOptics.BeamSplitter) (x y a b : Bool) {E : ℝ}
  (h :
    PhyslibQuantumMechanics.Bell.outProb (↑(U x).U) (↑(V y).U)
        (PhyslibQuantumOptics.PhotonCHSH.pair k) 0 0 =
      (1 + E) / 4) :
  (PhyslibQuantumOptics.PhotonCHSH.bell k U V).cell x y a b =
    (1 + (if a = b then 1 else -1) * E) / 4
```

Hypotheses:

- `h : PhyslibQuantumMechanics.Bell.outProb (↑(U x).U) (↑(V y).U) (PhyslibQuantumOptics.PhotonCHSH.pair k) 0 0 = (1 + E) / 4`

### `PhyslibQuantumOptics.PhotonCHSH.linear`

Linear polarisation analysis at the two chosen angles.

```lean
def PhyslibQuantumOptics.PhotonCHSH.linear (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def linear (k : Kind) (A B : Bool → ℝ) : Law :=
  bell k (fun x => pbs (A x)) (fun y => pbs (B y))
```

### `PhyslibQuantumOptics.PhotonCHSH.angle`

A sum of angles for Φ⁻ and Ψ⁺, a difference for Φ⁺ and Ψ⁻.

```lean
def PhyslibQuantumOptics.PhotonCHSH.angle (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (α β : ℝ) : ℝ
```

Definition:

```lean
def angle (k : Kind) (α β : ℝ) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => α - β
  | .phiMinus | .psiPlus => α + β
```

### `PhyslibQuantumOptics.PhotonCHSH.fringe`

The sign distinguishes parallel and crossed pairs in the lab basis.

```lean
def PhyslibQuantumOptics.PhotonCHSH.fringe (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (α β : ℝ) : ℝ
```

Definition:

```lean
def fringe (k : Kind) (α β : ℝ) : ℝ :=
  let c := Real.cos (2 * angle k α β)
  match k with
  | .phiPlus | .phiMinus => c
  | .psiPlus | .psiMinus => -c
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_joint`

Probability of both photons in the positive ports, from the tensor
product of the two Jones matrices.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_joint (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (α β : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb (↑(PhyslibQuantumOptics.PhotonCHSH.pbs α).U)
      (↑(PhyslibQuantumOptics.PhotonCHSH.pbs β).U) (PhyslibQuantumOptics.PhotonCHSH.pair k) 0 0 =
    (1 + PhyslibQuantumOptics.PhotonCHSH.fringe k α β) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_cell`

The four probabilities for any of the Bell inputs and any linear analyser settings.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_cell (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (A B : Bool → ℝ) (x y a b : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.linear k A B).cell x y a b =
    (1 + (if a = b then 1 else -1) * PhyslibQuantumOptics.PhotonCHSH.fringe k (A x) (B y)) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.singlet_cell`

Full singlet law including outcomes at orthogonal analyser ports.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.singlet_cell (A B : Bool → ℝ) (x y a b : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.psiMinus A B).cell x
      y a b =
    (1 + (if a = b then 1 else -1) * -Real.cos (2 * (A x - B y))) / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_corr`

The signed parity mean equals the stated polarisation fringe.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_corr (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (A B : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.PhotonCHSH.linear k A B).cell x y =
    PhyslibQuantumOptics.PhotonCHSH.fringe k (A x) (B y)
```

### `PhyslibQuantumOptics.PhotonCHSH.phaseScore`

The signed CHSH combination for a cosine of the sum of phases.

```lean
def PhyslibQuantumOptics.PhotonCHSH.phaseScore (A B : Bool → ℝ) : ℝ
```

Definition:

```lean
def phaseScore (A B : Bool → ℝ) : ℝ :=
  bellS (fun a b => Real.cos (a + b)) (A false) (A true) (B false) (B true)
```

### `PhyslibQuantumOptics.PhotonCHSH.phase_bound`

No four settings of the cosine fringe exceed 2√2 in absolute value.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.phase_bound (A B : Bool → ℝ) :
  |PhyslibQuantumOptics.PhotonCHSH.phaseScore A B| ≤ 2 * √2
```

### `PhyslibQuantumOptics.PhotonCHSH.phaseA`

Alice's quadrature pair.

```lean
def PhyslibQuantumOptics.PhotonCHSH.phaseA (x : Bool) : ℝ
```

Definition:

```lean
def phaseA (x : Bool) : ℝ := if x then pi / 2 else 0
```

### `PhyslibQuantumOptics.PhotonCHSH.phaseB`

Bob's settings for a fringe in the sum of phases.

```lean
def PhyslibQuantumOptics.PhotonCHSH.phaseB (y : Bool) : ℝ
```

Definition:

```lean
def phaseB (y : Bool) : ℝ := if y then pi / 4 else -pi / 4
```

### `PhyslibQuantumOptics.PhotonCHSH.optimal_phase`

The phase choices used for the balanced interferometers achieve equality.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.optimal_phase :
  PhyslibQuantumOptics.PhotonCHSH.phaseScore PhyslibQuantumOptics.PhotonCHSH.phaseA
      PhyslibQuantumOptics.PhotonCHSH.phaseB =
    2 * √2
```

### `PhyslibQuantumOptics.PhotonCHSH.parity`

Sign of the correlation at zero angle.

```lean
def PhyslibQuantumOptics.PhotonCHSH.parity : PhyslibQuantumOptics.PhotonCHSH.Kind → ℝ
```

Definition:

```lean
def parity : Kind → ℝ
  | .phiPlus | .phiMinus => 1
  | .psiPlus | .psiMinus => -1
```

### `PhyslibQuantumOptics.PhotonCHSH.bobPhase`

Bob's effective phase includes the orientation of the source.

```lean
def PhyslibQuantumOptics.PhotonCHSH.bobPhase (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (β : ℝ) : ℝ
```

Definition:

```lean
def bobPhase (k : Kind) (β : ℝ) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => -(2 * β)
  | .phiMinus | .psiPlus => 2 * β
```

### `PhyslibQuantumOptics.PhotonCHSH.fringe_phase`

The physical angle doubles in the phase of each correlation.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.fringe_phase (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (α β : ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.fringe k α β =
    PhyslibQuantumOptics.PhotonCHSH.parity k *
      Real.cos (2 * α + PhyslibQuantumOptics.PhotonCHSH.bobPhase k β)
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_score`

A phase and sign change reduces each polarisation score to the same cosine problem.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_score (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.linear k A B).cell false
      false =
    PhyslibQuantumOptics.PhotonCHSH.parity k *
      PhyslibQuantumOptics.PhotonCHSH.phaseScore (fun x => 2 * A x) fun y =>
        PhyslibQuantumOptics.PhotonCHSH.bobPhase k (B y)
```

### `PhyslibQuantumOptics.PhotonCHSH.aliceAngle`

Alice's physical angles 0, π/4.

```lean
def PhyslibQuantumOptics.PhotonCHSH.aliceAngle (x : Bool) : ℝ
```

Definition:

```lean
def aliceAngle (x : Bool) : ℝ := phaseA x / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.bobAngle`

Bob uses π/8 and −π/8 in the order fixed by the source.

```lean
def PhyslibQuantumOptics.PhotonCHSH.bobAngle (k : PhyslibQuantumOptics.PhotonCHSH.Kind) (y : Bool) : ℝ
```

Definition:

```lean
def bobAngle (k : Kind) (y : Bool) : ℝ :=
  match k with
  | .phiPlus | .psiMinus => -(phaseB y / 2)
  | .phiMinus | .psiPlus => phaseB y / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_attains`

Attainment with a signed score. In particular, Ψ⁻ gives −2√2.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_attains (k : PhyslibQuantumOptics.PhotonCHSH.Kind) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.PhotonCHSH.linear k PhyslibQuantumOptics.PhotonCHSH.aliceAngle
          (PhyslibQuantumOptics.PhotonCHSH.bobAngle k)).cell
      false false =
    PhyslibQuantumOptics.PhotonCHSH.parity k * (2 * √2)
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_optimal`

No other linear settings give a larger absolute CHSH score.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_optimal (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (A B : Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.linear k A B).cell false
        false| ≤
    |PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumOptics.PhotonCHSH.linear k PhyslibQuantumOptics.PhotonCHSH.aliceAngle
            (PhyslibQuantumOptics.PhotonCHSH.bobAngle k)).cell
        false false|
```
