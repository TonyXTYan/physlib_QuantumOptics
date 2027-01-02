# A squeezed source with exactly solvable sign binning

Module `PhyslibQuantumOptics.Sources.HomodyneExample`, source [`PhyslibQuantumOptics/Sources/HomodyneExample.lean`](../../../PhyslibQuantumOptics/Sources/HomodyneExample.lean).

The phase choices give analogue correlations 1/2, 1/2, 1/2 and −1/2.
After the two sign decisions the correlations are ±1/3. Every setting
has two winning cells of probability 1/3 and two losing cells of
probability 1/6.

### `PhyslibQuantumOptics.Homodyne.gain`

Squeezing with tanh(2r) = 1/√2.

```lean
def PhyslibQuantumOptics.Homodyne.gain : ℝ
```

Definition:

```lean
def gain : ℝ := Real.log (1 + sqrt 2) / 2
```

### `PhyslibQuantumOptics.Homodyne.gain_eq`

```lean
theorem PhyslibQuantumOptics.Homodyne.gain_eq :
  PhyslibQuantumOptics.CV.A PhyslibQuantumOptics.Homodyne.gain = √2 ∧
    PhyslibQuantumOptics.CV.B PhyslibQuantumOptics.Homodyne.gain = 1
```

### `PhyslibQuantumOptics.Homodyne.alice`

Alice measures position or momentum.

```lean
def PhyslibQuantumOptics.Homodyne.alice (x : Bool) : ℝ
```

Definition:

```lean
def alice (x : Bool) : ℝ := if x then pi/2 else 0
```

### `PhyslibQuantumOptics.Homodyne.bob`

Bob measures the two intermediate phases.

```lean
def PhyslibQuantumOptics.Homodyne.bob (y : Bool) : ℝ
```

Definition:

```lean
def bob (y : Bool) : ℝ := if y then pi/4 else -(pi/4)
```

### `PhyslibQuantumOptics.Homodyne.analogue`

```lean
theorem PhyslibQuantumOptics.Homodyne.analogue (x y : Bool) :
  2 * PhyslibQuantumOptics.CV.B PhyslibQuantumOptics.Homodyne.gain *
      Real.cos (PhyslibQuantumOptics.Homodyne.alice x + PhyslibQuantumOptics.Homodyne.bob y) =
    if (x && y) = true then -PhyslibQuantumOptics.CV.A PhyslibQuantumOptics.Homodyne.gain
    else PhyslibQuantumOptics.CV.A PhyslibQuantumOptics.Homodyne.gain
```

### `PhyslibQuantumOptics.Homodyne.exampleTable`

Both arms use the sign bin at each of their two distinct phases.

```lean
def PhyslibQuantumOptics.Homodyne.exampleTable : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def exampleTable := table gain alice bob signBin signBin
```

### `PhyslibQuantumOptics.Homodyne.example_eq`

Complete distribution of the sign decisions.

```lean
theorem PhyslibQuantumOptics.Homodyne.example_eq :
  PhyslibQuantumOptics.Homodyne.exampleTable = PhyslibQuantumMechanics.Fine.isotropic (1 / 3)
```

### `PhyslibQuantumOptics.Homodyne.example_score`

```lean
theorem PhyslibQuantumOptics.Homodyne.example_score :
  PhyslibQuantumMechanics.Fine.score PhyslibQuantumOptics.Homodyne.exampleTable false false = 4 / 3
```

### `PhyslibQuantumOptics.Homodyne.example_game`

```lean
theorem PhyslibQuantumOptics.Homodyne.example_game :
  PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumOptics.Homodyne.exampleTable =
    2 / 3
```
