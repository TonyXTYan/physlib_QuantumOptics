# Franson interference with a passive splitter at each entrance

Module `PhyslibQuantumOptics.Sources.Franson`, source [`PhyslibQuantumOptics/Sources/Franson.lean`](../../../PhyslibQuantumOptics/Sources/Franson.lean).

Two balanced interferometers have the same nonzero imbalance. The source
is coherent over the common delay. Short–short and long–long histories
overlap coherently with no distinguishing absolute emission time, while
the two crossed histories are resolved by their opposite relative delays.
These are assumptions of the three-peak model. There is one pair per trial.

* `central` and `sides` calculate the probabilities from path amplitudes.
* `conditional` recovers the path fringe on the central half of the data.
* `all_peaks` and `unfiltered_local` show that retaining all output bits
  gives a local table for any four phases. The peak cut uses both times
  and is unavailable to either station acting alone.

### `PhyslibQuantumOptics.PhotonCHSH.Franson.Peak`

Relative delay with Alice's time minus Bob's as the sign convention.

```lean
inductive PhyslibQuantumOptics.PhotonCHSH.Franson.Peak : Type
```

Definition:

```lean
inductive Peak
  | early | central | late
  deriving DecidableEq
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.arm`

Product of the two balanced splitter amplitudes along one arm.
The long arm acquires the analyser phase. Port zero is true.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.arm (α : ℝ) (a long : Bool) : ℂ
```

Definition:

```lean
def arm (α : ℝ) (a long : Bool) : ℂ :=
  if long then (if a then ph α else -ph α) / 2 else 1 / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.peak`

The passive distribution of both ports and their relative delay.
Only equal-delay alternatives are summed before taking the squared norm.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.peak (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.Peak → ℝ
```

Definition:

```lean
def peak (A B : Bool → ℝ) (x y a b : Bool) : Peak → ℝ
  | .early => normSq (arm (A x) a false * arm (B y) b true)
  | .central => normSq (arm (A x) a false * arm (B y) b false +
                       arm (A x) a true * arm (B y) b true)
  | .late => normSq (arm (A x) a true * arm (B y) b false)
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.sides`

Both side peaks have independent uniform outputs with weight 1/4 per peak.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.sides (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
        PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.early =
      1 / 16 ∧
    PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
        PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.late =
      1 / 16
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.central`

The interfering histories give half of each path probability.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.central (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
      PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.central =
    (PhyslibQuantumOptics.PhotonCHSH.path A B).cell x y a b / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.fraction`

The probability of falling into the central peak is 1/2 at every setting pair.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.fraction (A B : Bool → ℝ) (x y : Bool) :
  ∑ a,
      ∑ b,
        PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
          PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.central =
    1 / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.selected`

Conditional probability given that the two time tags coincide.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.selected (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def selected : Fine.Table := fun x y a b =>
  peak A B x y a b .central / (∑ i, ∑ j, peak A B x y i j .central)
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.conditional`

The exact conditional fringe has unit visibility.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.conditional (A B : Bool → ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.selected A B =
    (PhyslibQuantumOptics.PhotonCHSH.path A B).cell
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered`

The output table when no trial is discarded.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def unfiltered : Law := white (path A B) (1/2) (by norm_num)
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.all_peaks`

Adding observed counts over the three peaks gives the output law.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.all_peaks (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
          PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.early +
        PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
          PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.central +
      PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
        PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.late =
    (PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered A B).cell x y a b
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.total`

Every joint distribution of ports and relative delays is normalised.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.total (A B : Bool → ℝ) (x y : Bool) :
  ∑ a,
      ∑ b,
        (PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
              PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.early +
            PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
              PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.central +
          PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B x y a b
            PhyslibQuantumOptics.PhotonCHSH.Franson.Peak.late) =
    1
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.dilution`

Without the timing cut every signed facet is halved.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.dilution (A B : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered A B).cell x
      y =
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.Franson.selected A B) x y /
      2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.contrast`

At the optimal phases the central score is 2√2 and the raw score is √2.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.contrast :
  PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumOptics.PhotonCHSH.Franson.selected PhyslibQuantumOptics.PhotonCHSH.phaseA
          PhyslibQuantumOptics.PhotonCHSH.phaseB)
        false false =
      2 * √2 ∧
    PhyslibQuantumMechanics.Fine.score
        (PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered PhyslibQuantumOptics.PhotonCHSH.phaseA
            PhyslibQuantumOptics.PhotonCHSH.phaseB).cell
        false false =
      √2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered_local`

Keeping all three peaks admits a local model for every choice of phases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered_local (A B : Bool → ℝ) :
  (PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered A B).IsLocal
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.recorded_local`

White replacement, routing errors and local counters cannot turn
the all-trial port table into a violation.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.recorded_local (A B : Bool → ℝ)
  (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  (s.recorded (PhyslibQuantumOptics.PhotonCHSH.Franson.unfiltered A B)).IsLocal
```
