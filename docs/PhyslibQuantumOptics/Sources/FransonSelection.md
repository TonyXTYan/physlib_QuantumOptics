# A local simulation of the three Franson peaks

Module `PhyslibQuantumOptics.Sources.FransonSelection`, source [`PhyslibQuantumOptics/Sources/FransonSelection.lean`](../../../PhyslibQuantumOptics/Sources/FransonSelection.lean).

A setting-independent source supplies three fair bits. The first guesses
Alice's setting, the second proposes her output, and the third is Bob's
time tag. The stations always report a port and a time. Alice matches
Bob's tag precisely when the guess was right. Bob samples a port given
only his own setting and the source bits. The two stations use independent
local randomness conditional on those bits.

* `any_fringe` reproduces an arbitrary fair central table and two uniform
  side peaks, with weights 1/2, 1/4 and 1/4 respectively.
* `simulation` includes the Franson settings with conditional score 2√2.
  The model reproduces the relative-delay histogram with both output
  labels. No distribution of absolute times relative to an external
  clock is asserted.

### `PhyslibQuantumOptics.PhotonCHSH.Franson.Plan`

Guess, proposed output and reference tag. All eight plans have weight 1/8.

```lean
abbrev PhyslibQuantumOptics.PhotonCHSH.Franson.Plan : Type
```

Definition:

```lean
abbrev Plan := Bool × Bool × Bool
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.Station`

A local conditional distribution of a port bit and a time tag.
The arguments are the plan, own setting, port and tag, in that order.

```lean
structure PhyslibQuantumOptics.PhotonCHSH.Franson.Station : Type
```

Definition:

```lean
structure Station where
  mass : Plan → Bool → Bool → Bool → ℝ
  nonneg : ∀ p x a t, 0 ≤ mass p x a t
  total : ∀ p x, ∑ a, ∑ t, mass p x a t = 1
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.histogram`

Relative-delay histogram from two conditionally independent stations.
The early peak has Alice's tag false and Bob's true.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.histogram
  (U V : PhyslibQuantumOptics.PhotonCHSH.Franson.Station) (x y a b : Bool)
  (k : PhyslibQuantumOptics.PhotonCHSH.Franson.Peak) : ℝ
```

Definition:

```lean
def histogram (U V : Station) (x y a b : Bool) (k : Peak) : ℝ :=
  (∑ p : Plan, match k with
    | .early => U.mass p x a false * V.mass p y b true
    | .central => U.mass p x a false * V.mass p y b false +
                  U.mass p x a true * V.mass p y b true
    | .late => U.mass p x a true * V.mass p y b false) / 8
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.LocalPeaks`

A single pair of stations and the uniform shared plan reproduce every
port and delay cell at every setting pair.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.LocalPeaks
  (P : Bool → Bool → Bool → Bool → PhyslibQuantumOptics.PhotonCHSH.Franson.Peak → ℝ) : Prop
```

Definition:

```lean
def LocalPeaks (P : Bool → Bool → Bool → Bool → Peak → ℝ) : Prop :=
  ∃ U V : Station, P = histogram U V
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.alice`

A correct guess gives the proposed output at the shared time.
On a wrong guess report a fresh fair bit at the other time.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.alice : PhyslibQuantumOptics.PhotonCHSH.Franson.Station
```

Definition:

```lean
def alice : Station where
  mass p x a t :=
    if p.1 = x then (if p.2.1 = a ∧ p.2.2 = t then 1 else 0)
    else (if p.2.2 = t then 0 else 1 / 2)
  nonneg p x a t := by split <;> split <;> norm_num
  total p x := by
    rcases p with ⟨g,c,r⟩
    simp only [Fintype.sum_bool]
    cases c <;> cases r <;> by_cases h : g = x <;> norm_num [h]
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.bob`

Bob's response conditions the target table on the guess and proposed
bit, without knowledge of Alice's actual setting or output.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.bob (q : PhyslibQuantumOptics.Eberhard.Law)
  (hq : PhyslibQuantumOptics.PhotonCHSH.Fair q) : PhyslibQuantumOptics.PhotonCHSH.Franson.Station
```

Definition:

```lean
def bob (q : Law) (hq : Fair q) : Station where
  mass p y b t := if p.2.2 = t then 2 * q.cell p.1 y p.2.1 b else 0
  nonneg p y b t := by split <;> first | exact mul_nonneg (by norm_num) (q.nonneg ..) | exact le_rfl
  total p y := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, row hq]
    norm_num
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.fringePeaks`

A candidate histogram with the designated conditional law q and
independent fair outputs in both side peaks.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Franson.fringePeaks (q : PhyslibQuantumOptics.Eberhard.Law)
  (x y a b : Bool) : PhyslibQuantumOptics.PhotonCHSH.Franson.Peak → ℝ
```

Definition:

```lean
def fringePeaks (q : Law) (x y a b : Bool) : Peak → ℝ
  | .early | .late => 1/16
  | .central => q.cell x y a b / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.Franson.reproduce`

Equality of every histogram entry, including all the rejected trials.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.reproduce (q : PhyslibQuantumOptics.Eberhard.Law)
  (hq : PhyslibQuantumOptics.PhotonCHSH.Fair q) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.fringePeaks q =
    PhyslibQuantumOptics.PhotonCHSH.Franson.histogram PhyslibQuantumOptics.PhotonCHSH.Franson.alice
      (PhyslibQuantumOptics.PhotonCHSH.Franson.bob q hq)
```

Hypotheses:

- `hq : PhyslibQuantumOptics.PhotonCHSH.Fair q`

### `PhyslibQuantumOptics.PhotonCHSH.Franson.any_fringe`

Any fair central law, even one with a maximal conditional violation,
is compatible with these three relative-delay peaks from a local model.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.any_fringe (q : PhyslibQuantumOptics.Eberhard.Law)
  (hq : PhyslibQuantumOptics.PhotonCHSH.Fair q) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.LocalPeaks
    (PhyslibQuantumOptics.PhotonCHSH.Franson.fringePeaks q)
```

Hypotheses:

- `hq : PhyslibQuantumOptics.PhotonCHSH.Fair q`

### `PhyslibQuantumOptics.PhotonCHSH.Franson.simulation`

Each four-setting Franson experiment has a local relative-delay model.
The central filter compares both tags, so the set of retained plans may
change with a choice of setting despite its constant weight.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Franson.simulation (A B : Bool → ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.Franson.LocalPeaks
    (PhyslibQuantumOptics.PhotonCHSH.Franson.peak A B)
```
