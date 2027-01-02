# Independent dropout of parity records

Module `PhyslibQuantumOptics.Sources.ParityReadout`, source [`PhyslibQuantumOptics/Sources/ParityReadout.lean`](../../../PhyslibQuantumOptics/Sources/ParityReadout.lean).

Each station reports its ideal parity bit with a fixed probability.
Otherwise it reports even (+1). The dropout flags are independent of
the state, settings, outcomes and one another. This model concerns
loss of a whole parity record after analysis. Absorption of individual
photons before analysis would require a different channel.

The coefficients of the single-station terms depend on both retention
probabilities. These terms are nonnegative for the squeezed Gaussian.
The high-retention example therefore admits a simple lower bound
using just the ideal score. At low retention all four upper CHSH
bounds follow by relabelling the Clauser–Horne efficiency bound.

### `PhyslibQuantumOptics.CV.Parity.law`

Send the odd bit through the existing binary click channel.

```lean
def PhyslibQuantumOptics.CV.Parity.law (r : ℝ) (u v : Bool → ℝ) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def law : Law where
  cell := table r u v
  nonneg := (valid r u v).1
  total := (valid r u v).2
  alice x := (1 + sign true * marginal r (u x)) / 2
  bob y := (1 + sign true * marginal r (v y)) / 2
  left x y := row r u v x y true
  right x y := column r u v x y true
```

### `PhyslibQuantumOptics.CV.Parity.recorded`

Each missing record is assigned even parity. Both settings are
retained, including when both parity records are missing.

```lean
def PhyslibQuantumOptics.CV.Parity.recorded (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def recorded : Fine.Table :=
  ((law r u v).read (.clean p.val p.property) (.clean q.val q.property)).cell
```

### `PhyslibQuantumOptics.CV.Parity.recorded_valid`

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_valid (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.CV.Parity.recorded r u v p q)
```

### `PhyslibQuantumOptics.CV.Parity.recorded_no_signal`

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_no_signal (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.CV.Parity.recorded r u v p q)
```

### `PhyslibQuantumOptics.CV.Parity.recorded_cell`

Sum over the four possible combinations of record availability.

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_cell (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (x y a b : Bool) :
  PhyslibQuantumOptics.CV.Parity.recorded r u v p q x y a b =
    ((↑p * ↑q * PhyslibQuantumOptics.CV.Parity.table r u v x y a b +
          ↑p * (1 - ↑q) *
            if b = true then 0
            else
              (1 +
                  PhyslibQuantumOptics.CV.Parity.sign a *
                    PhyslibQuantumOptics.CV.marginal r (u x)) /
                2) +
        (1 - ↑p) * ↑q *
          if a = true then 0
          else
            (1 + PhyslibQuantumOptics.CV.Parity.sign b * PhyslibQuantumOptics.CV.marginal r (v y)) /
              2) +
      (1 - ↑p) * (1 - ↑q) * if (a || b) = true then 0 else 1
```

### `PhyslibQuantumOptics.CV.Parity.recorded_ideal`

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_ideal (r : ℝ) (u v : Bool → ℝ) :
  PhyslibQuantumOptics.CV.Parity.recorded r u v 1 1 = PhyslibQuantumOptics.CV.Parity.table r u v
```

### `PhyslibQuantumOptics.CV.Parity.retained_cell`

Conditional on both reports being available, all ideal cells
reappear even at arbitrarily low positive retention.

```lean
theorem PhyslibQuantumOptics.CV.Parity.retained_cell (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (hp : 0 < ↑p) (hq : 0 < ↑q) (x y a b : Bool) :
  ↑p * ↑q * PhyslibQuantumOptics.CV.Parity.table r u v x y a b /
      ∑ i, ∑ j, ↑p * ↑q * PhyslibQuantumOptics.CV.Parity.table r u v x y i j =
    PhyslibQuantumOptics.CV.Parity.table r u v x y a b
```

Hypotheses:

- `hp : 0 < ↑p`
- `hq : 0 < ↑q`

### `PhyslibQuantumOptics.CV.Parity.recorded_corr`

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_corr (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibQuantumOptics.CV.Parity.recorded r u v p q) x y =
    ↑p * ↑q * PhyslibQuantumOptics.CV.joint r (u x) (v y) +
          ↑p * (1 - ↑q) * PhyslibQuantumOptics.CV.marginal r (u x) +
        (1 - ↑p) * ↑q * PhyslibQuantumOptics.CV.marginal r (v y) +
      (1 - ↑p) * (1 - ↑q)
```

### `PhyslibQuantumOptics.CV.Parity.recorded_score`

The single-station terms use precisely the two settings opposite
the negative term in the signed CHSH combination.

```lean
theorem PhyslibQuantumOptics.CV.Parity.recorded_score (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.recorded r u v p q) x y =
    ↑p * ↑q * PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) x y +
          2 * ↑p * (1 - ↑q) * PhyslibQuantumOptics.CV.marginal r (u x) +
        2 * (1 - ↑p) * ↑q * PhyslibQuantumOptics.CV.marginal r (v y) +
      2 * (1 - ↑p) * (1 - ↑q)
```

### `PhyslibQuantumOptics.CV.Parity.score_floor`

At least 99% retention on both arms preserves a score of 2.2
whenever the chosen ideal settings give at least 2.26.

```lean
theorem PhyslibQuantumOptics.CV.Parity.score_floor (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (hp : 99 / 100 ≤ ↑p) (hq : 99 / 100 ≤ ↑q)
  (hs :
    226 / 100 ≤
      PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) false false) :
  22 / 10 ≤
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.recorded r u v p q) false
      false
```

Hypotheses:

- `hp : 99 / 100 ≤ ↑p`
- `hq : 99 / 100 ≤ ↑q`
- `hs : 226 / 100 ≤ PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) false false`

### `PhyslibQuantumOptics.CV.Parity.win_floor`

```lean
theorem PhyslibQuantumOptics.CV.Parity.win_floor (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (hp : 99 / 100 ≤ ↑p) (hq : 99 / 100 ≤ ↑q)
  (hs :
    226 / 100 ≤
      PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) false false) :
  31 / 40 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game
      (PhyslibQuantumOptics.CV.Parity.recorded r u v p q)
```

Hypotheses:

- `hp : 99 / 100 ≤ ↑p`
- `hq : 99 / 100 ≤ ↑q`
- `hs : 226 / 100 ≤ PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.table r u v) false false`

### `PhyslibQuantumOptics.CV.Parity.dropout_local`

At equal retention this includes all efficiencies up to 2/3.
The conclusion is locality of the entire recorded table.

```lean
theorem PhyslibQuantumOptics.CV.Parity.dropout_local (r : ℝ) (u v : Bool → ℝ) (p q : ↑(Set.Icc 0 1))
  (h : 3 * ↑p * ↑q ≤ ↑p + ↑q) :
  PhyslibQuantumOptics.CV.Parity.recorded r u v p q ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : 3 * ↑p * ↑q ≤ ↑p + ↑q`
