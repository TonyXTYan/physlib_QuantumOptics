# A finite displaced-parity experiment

Module `PhyslibQuantumOptics.Sources.ParityExample`, source [`PhyslibQuantumOptics/Sources/ParityExample.lean`](../../../PhyslibQuantumOptics/Sources/ParityExample.lean).

Choose the squeeze and centres so that all four parity correlations
are rational. At least 99% independent retention of each whole parity
record suffices to certify a violation, including missed records as +1.
A control shows how retaining only double successes can hide locality
of the assigned table. This loss acts after the measurement.

### `PhyslibQuantumOptics.CV.Parity.squeeze`

Squeeze parameter of the example, in oscillator units.

```lean
def PhyslibQuantumOptics.CV.Parity.squeeze : ℝ
```

Definition:

```lean
def squeeze := log 2
```

### `PhyslibQuantumOptics.CV.Parity.width`

Squared separation scale of the four centres.

```lean
def PhyslibQuantumOptics.CV.Parity.width : ℝ
```

Definition:

```lean
def width := 4 * log (32/31)
```

### `PhyslibQuantumOptics.CV.Parity.sample`

Ideal all-trial table with finite squeezing.

```lean
def PhyslibQuantumOptics.CV.Parity.sample : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def sample := table squeeze (alice squeeze width) (bob squeeze width)
```

### `PhyslibQuantumOptics.CV.Parity.sample_score`

```lean
theorem PhyslibQuantumOptics.CV.Parity.sample_score :
  PhyslibQuantumMechanics.Fine.score PhyslibQuantumOptics.CV.Parity.sample false false =
    (31 / 32) ^ 4 + 2 * (31 / 32) ^ 5 - (31 / 32) ^ 36
```

### `PhyslibQuantumOptics.CV.Parity.sample_floor`

```lean
theorem PhyslibQuantumOptics.CV.Parity.sample_floor :
  226 / 100 ≤ PhyslibQuantumMechanics.Fine.score PhyslibQuantumOptics.CV.Parity.sample false false
```

### `PhyslibQuantumOptics.CV.Parity.sample_nonlocal`

```lean
theorem PhyslibQuantumOptics.CV.Parity.sample_nonlocal :
  PhyslibQuantumOptics.CV.Parity.sample ∉ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.CV.Parity.design`

Alice and Bob keep independently announced parity results with
probabilities p and q. An absent result receives +1 on that trial.

```lean
def PhyslibQuantumOptics.CV.Parity.design (p q : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def design (p q : Set.Icc (0:ℝ) 1) :=
  recorded squeeze (alice squeeze width) (bob squeeze width) p q
```

### `PhyslibQuantumOptics.CV.Parity.design_valid`

```lean
theorem PhyslibQuantumOptics.CV.Parity.design_valid (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.CV.Parity.design p q)
```

### `PhyslibQuantumOptics.CV.Parity.design_win`

```lean
theorem PhyslibQuantumOptics.CV.Parity.design_win {p q : ↑(Set.Icc 0 1)} (hp : 99 / 100 ≤ ↑p)
  (hq : 99 / 100 ≤ ↑q) :
  31 / 40 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game (PhyslibQuantumOptics.CV.Parity.design p q)
```

Hypotheses:

- `hp : 99 / 100 ≤ ↑p`
- `hq : 99 / 100 ≤ ↑q`

### `PhyslibQuantumOptics.CV.Parity.asymmetric`

Concrete unequal retention rates, assigning every failure.

```lean
def PhyslibQuantumOptics.CV.Parity.asymmetric : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def asymmetric := design ⟨99/100, by norm_num⟩ ⟨199/200, by norm_num⟩
```

### `PhyslibQuantumOptics.CV.Parity.asymmetric_win`

```lean
theorem PhyslibQuantumOptics.CV.Parity.asymmetric_win :
  31 / 40 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumOptics.CV.Parity.asymmetric
```

### `PhyslibQuantumOptics.CV.Parity.selection_control`

At two thirds retention on each arm, the full assigned table has
a local model. The doubly retained sample has exactly the violating
law, cell by cell.

```lean
theorem PhyslibQuantumOptics.CV.Parity.selection_control :
  have e := ⟨2 / 3, ⋯⟩;
  PhyslibQuantumOptics.CV.Parity.design e e ∈ PhyslibQuantumMechanics.Fine.localPolytope ∧
    PhyslibQuantumOptics.CV.Parity.sample ∉ PhyslibQuantumMechanics.Fine.localPolytope ∧
      ∀ (x y a b : Bool),
        ↑e * ↑e * PhyslibQuantumOptics.CV.Parity.sample x y a b /
            ∑ i, ∑ j, ↑e * ↑e * PhyslibQuantumOptics.CV.Parity.sample x y i j =
          PhyslibQuantumOptics.CV.Parity.sample x y a b
```
