# Bell trials with local time tags

Module `PhyslibQuantumOptics.Sources.BellTiming`, source [`PhyslibQuantumOptics/Sources/BellTiming.lean`](../../../PhyslibQuantumOptics/Sources/BellTiming.lean).

Give every herald a common index before choosing the settings. Each station
checks its own designated detector inside a gate for this index. No click
scores false and one or more clicks score true. No trial is lost.

* `Gates.unique` and `Gates.click_iff_origin` certify unambiguous assignment
  for separated gates when every candidate tag has a bounded time error.
* `Gates.local_bound` permits arbitrary local tag lists, including misses
  and multiple detections. A common selection weight can include a herald
  determined before the settings.
* `Trap.postselection` and `Trap.coincidence` give two local models in
  which the accepted sample wins every CHSH game. Every setting pair
  has the same retention rate and the retained bits are locally uniform.

The clock bounds are conditions on the experiment. Even a wide gate with
well separated neighbours cannot justify subsequently conditioning on the
presence of both clicks or on the difference of their time tags.

### `PhyslibQuantumOptics.BellTiming.Gates`

A sequence of closed gates. The strict gap excludes overlap at the endpoints.

```lean
structure PhyslibQuantumOptics.BellTiming.Gates : Type
```

Definition:

```lean
structure Gates where
  /-- Nominal detection time, which can include a known propagation delay. -/
  centre : ℕ → ℝ
  /-- Half-width of every gate. -/
  width : ℝ
  /-- The nominal arrival falls in its gate. -/
  nonneg : 0 ≤ width
  /-- Two different gates are separated by a positive gap. -/
  apart : ∀ i j, i ≠ j → 2 * width < |centre i - centre j|
```

### `PhyslibQuantumOptics.BellTiming.Gates.periodic`

A pulse train whose period exceeds the full gate width.

```lean
def PhyslibQuantumOptics.BellTiming.Gates.periodic (start period width : ℝ) (hw : 0 ≤ width)
  (hp : 2 * width < period) : PhyslibQuantumOptics.BellTiming.Gates
```

Definition:

```lean
def periodic (start period width : ℝ) (hw : 0 ≤ width) (hp : 2 * width < period) : Gates where
  centre n := start + (n : ℝ) * period
  width := width
  nonneg := hw
  apart := by
    intro i j h
    have hstep : ∀ m n : ℕ, m < n →
        2 * width < start + (n : ℝ) * period - (start + (m : ℝ) * period) := by
      intro m n hmn
      have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ period by linarith)]
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [abs_sub_comm]
      exact (hstep i j h').trans_le (le_abs_self _)
    · exact (hstep j i h').trans_le (le_abs_self _)
```

### `PhyslibQuantumOptics.BellTiming.Gates.unique`

A time stamp can belong to at most one trial.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.unique (G : PhyslibQuantumOptics.BellTiming.Gates) {t : ℝ}
  {i j : ℕ} (hi : |t - G.centre i| ≤ G.width) (hj : |t - G.centre j| ≤ G.width) : i = j
```

Hypotheses:

- `hi : |t - G.centre i| ≤ G.width`
- `hj : |t - G.centre j| ≤ G.width`

### `PhyslibQuantumOptics.BellTiming.Gates.click`

Local threshold detector. The list contains the time tags from the
designated output only. A click at another output has no veto power.

```lean
def PhyslibQuantumOptics.BellTiming.Gates.click (G : PhyslibQuantumOptics.BellTiming.Gates) (n : ℕ)
  (tags : List ℝ) : Bool
```

Definition:

```lean
def click (n : ℕ) (tags : List ℝ) : Bool :=
  tags.any fun t => decide (|t - G.centre n| ≤ G.width)
```

### `PhyslibQuantumOptics.BellTiming.Gates.click_iff`

Every gated click, including a background click, counts.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.click_iff (G : PhyslibQuantumOptics.BellTiming.Gates) (n : ℕ)
  (tags : List ℝ) : G.click n tags = true ↔ ∃ t ∈ tags, |t - G.centre n| ≤ G.width
```

### `PhyslibQuantumOptics.BellTiming.Gates.click_nil`

A missed trial is retained with output false.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.click_nil (G : PhyslibQuantumOptics.BellTiming.Gates)
  (n : ℕ) : G.click n [] = false
```

### `PhyslibQuantumOptics.BellTiming.Gates.click_append`

The station takes the logical OR of all detections. In particular
two clicks in the same gate have the same bit as one.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.click_append (G : PhyslibQuantumOptics.BellTiming.Gates)
  (n : ℕ) (xs ys : List ℝ) : G.click n (xs ++ ys) = (G.click n xs || G.click n ys)
```

### `PhyslibQuantumOptics.BellTiming.Gates.click_iff_origin`

If the tag error relative to the generating trial is within the
budget, the detector reports exactly the trials with a designated tag.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.click_iff_origin (G : PhyslibQuantumOptics.BellTiming.Gates)
  (n : ℕ) (tags : List ℝ) (origin : ℝ → ℕ) (h : ∀ t ∈ tags, |t - G.centre (origin t)| ≤ G.width) :
  G.click n tags = true ↔ ∃ t ∈ tags, origin t = n
```

Hypotheses:

- `h : ∀ t ∈ tags, |t - G.centre (origin t)| ≤ G.width`

### `PhyslibQuantumOptics.BellTiming.Gates.indicator`

A station's positive bit as a real indicator.

```lean
def PhyslibQuantumOptics.BellTiming.Gates.indicator (G : PhyslibQuantumOptics.BellTiming.Gates) (n : ℕ)
  (tags : List ℝ) : ℝ
```

Definition:

```lean
def indicator (n : ℕ) (tags : List ℝ) : ℝ := if G.click n tags then 1 else 0
```

### `PhyslibQuantumOptics.BellTiming.Gates.score`

For two local lists, take the signed sum of coincidences minus
the two singles. Both stations use the same pre-assigned trial number.

```lean
def PhyslibQuantumOptics.BellTiming.Gates.score (G H : PhyslibQuantumOptics.BellTiming.Gates) (n : ℕ)
  (A B : Bool → List ℝ) : ℝ
```

Definition:

```lean
def score (H : Gates) (n : ℕ) (A B : Bool → List ℝ) : ℝ :=
  let a x := G.indicator n (A x)
  let b y := H.indicator n (B y)
  a false * b false + a false * b true + a true * b false -
    a true * b true - a false - b false
```

### `PhyslibQuantumOptics.BellTiming.Gates.local_bound`

A nonnegative weight applied before the settings preserves the local
bound even if it varies with the hidden state. Each station can use its own
clock, gate widths and arbitrarily setting-dependent tags. Normalising by
a positive total herald weight therefore preserves the bound too.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.local_bound.{u_1}
  (G H : PhyslibQuantumOptics.BellTiming.Gates) (n : ℕ) {ι : Type u_1} [Fintype ι] (w : ι → ℝ)
  (hw : ∀ (i : ι), 0 ≤ w i) (A B : ι → Bool → List ℝ) : ∑ i, w i * G.score H n (A i) (B i) ≤ 0
```

Hypotheses:

- `hw : ∀ (i : ι), 0 ≤ w i`

### `PhyslibQuantumOptics.BellTiming.Gates.example_gates`

With centres spaced by ten ticks and width two, tags at either edge
of the second gate count once. Neither can count in the first gate.

```lean
theorem PhyslibQuantumOptics.BellTiming.Gates.example_gates :
  have G := PhyslibQuantumOptics.BellTiming.Gates.periodic 5 10 2 ⋯ ⋯;
  G.click 1 [13, 17] = true ∧ G.click 0 [13, 17] = false
```

## Two postselection traps

### `PhyslibQuantumOptics.BellTiming.Trap.Plan`

Four uniform independent hidden bits. The first two specify the one
losing setting pair, the third flips both outputs, and the fourth selects
which detector may miss.

```lean
abbrev PhyslibQuantumOptics.BellTiming.Trap.Plan : Type
```

Definition:

```lean
abbrev Plan := (Bool × Bool) × Bool × Bool
```

### `PhyslibQuantumOptics.BellTiming.Trap.alice`

Alice's predetermined output, using only her own setting.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.alice (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x : Bool) : Bool
```

Definition:

```lean
def alice (p : Plan) (x : Bool) : Bool := (x && !p.1.2) ^^ p.2.1
```

### `PhyslibQuantumOptics.BellTiming.Trap.bob`

Bob's predetermined output, using only his own setting.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.bob (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (y : Bool) : Bool
```

Definition:

```lean
def bob (p : Plan) (y : Bool) : Bool :=
  (y && !p.1.1) ^^ (!p.1.1 && !p.1.2) ^^ p.2.1
```

### `PhyslibQuantumOptics.BellTiming.Trap.loss_iff`

The output product fails precisely at the designated losing pair.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.loss_iff (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x y : Bool) :
  (PhyslibQuantumOptics.BellTiming.Trap.alice p x ^^ PhyslibQuantumOptics.BellTiming.Trap.bob p y) ≠
      (x && y) ↔
    (x, y) = p.1
```

### `PhyslibQuantumOptics.BellTiming.Trap.firesA`

In the detection example, one station may fail to fire at its local
setting in the losing pair.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.firesA (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x : Bool) : Bool
```

Definition:

```lean
def firesA (p : Plan) (x : Bool) : Bool := p.2.2 || x != p.1.1
```

### `PhyslibQuantumOptics.BellTiming.Trap.firesB`

If Alice is guaranteed to fire at both settings, Bob may miss.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.firesB (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (y : Bool) : Bool
```

Definition:

```lean
def firesB (p : Plan) (y : Bool) : Bool := !p.2.2 || y != p.1.2
```

### `PhyslibQuantumOptics.BellTiming.Trap.detected`

Keep only double detections.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.detected (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x y : Bool) : Bool
```

Definition:

```lean
def detected (p : Plan) (x y : Bool) : Bool := firesA p x && firesB p y
```

### `PhyslibQuantumOptics.BellTiming.Trap.timeA`

In the time example every trial fires, with an early or central tag.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.timeA (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x : Bool) : ℕ
```

Definition:

```lean
def timeA (p : Plan) (x : Bool) : ℕ := if x == p.1.1 then 0 else 1
```

### `PhyslibQuantumOptics.BellTiming.Trap.timeB`

Bob produces a late or central tag.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.timeB (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (y : Bool) : ℕ
```

Definition:

```lean
def timeB (p : Plan) (y : Bool) : ℕ := if y == p.1.2 then 2 else 1
```

### `PhyslibQuantumOptics.BellTiming.Trap.coincident`

Keep tags separated by at most one clock tick.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.coincident (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x y : Bool) : Bool
```

Definition:

```lean
def coincident (p : Plan) (x y : Bool) : Bool :=
  decide (timeA p x ≤ timeB p y + 1 ∧ timeB p y ≤ timeA p x + 1)
```

### `PhyslibQuantumOptics.BellTiming.Trap.coincident_iff`

The timing cut removes exactly the losses.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.coincident_iff (p : PhyslibQuantumOptics.BellTiming.Trap.Plan)
  (x y : Bool) :
  PhyslibQuantumOptics.BellTiming.Trap.coincident p x y = true ↔
    (PhyslibQuantumOptics.BellTiming.Trap.alice p x ^^
        PhyslibQuantumOptics.BellTiming.Trap.bob p y) =
      (x && y)
```

### `PhyslibQuantumOptics.BellTiming.Trap.count`

Number of the sixteen equally likely plans accepted at this setting pair
and producing these outputs.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.count
  (keep : PhyslibQuantumOptics.BellTiming.Trap.Plan → Bool → Bool → Bool) (x y a b : Bool) : ℕ
```

Definition:

```lean
def count (keep : Plan → Bool → Bool → Bool) (x y a b : Bool) : ℕ :=
  ∑ p : Plan, if keep p x y && (alice p x == a) && (bob p y == b) then 1 else 0
```

### `PhyslibQuantumOptics.BellTiming.Trap.accepted`

Total number accepted among the sixteen plans.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.accepted
  (keep : PhyslibQuantumOptics.BellTiming.Trap.Plan → Bool → Bool → Bool) (x y : Bool) : ℕ
```

Definition:

```lean
def accepted (keep : Plan → Bool → Bool → Bool) (x y : Bool) : ℕ :=
  ∑ a, ∑ b, count keep x y a b
```

### `PhyslibQuantumOptics.BellTiming.Trap.unselected`

Raw trials have win probability 12/16. Neither bit reveals
the remote setting.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.unselected (x y a b : Bool) :
  PhyslibQuantumOptics.BellTiming.Trap.count (fun x x_1 x_2 => true) x y a b =
    if ((a ^^ b) == (x && y)) = true then 6 else 2
```

### `PhyslibQuantumOptics.BellTiming.Trap.singles`

Either detector has apparent efficiency 3/4 at each setting.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.singles (x y : Bool) :
  (∑ p, if PhyslibQuantumOptics.BellTiming.Trap.firesA p x = true then 1 else 0) = 12 ∧
    (∑ p, if PhyslibQuantumOptics.BellTiming.Trap.firesB p y = true then 1 else 0) = 12
```

### `PhyslibQuantumOptics.BellTiming.Trap.conditional`

The observed output law after discarding rejected trials.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.conditional
  (keep : PhyslibQuantumOptics.BellTiming.Trap.Plan → Bool → Bool → Bool) (x y a b : Bool) : ℝ
```

Definition:

```lean
def conditional (keep : Plan → Bool → Bool → Bool) (x y a b : Bool) : ℝ :=
  (count keep x y a b : ℝ) / accepted keep x y
```

### `PhyslibQuantumOptics.BellTiming.Trap.perfect`

Each winning pair of outputs has conditional probability one half.
The two losing pairs have zero probability.

```lean
def PhyslibQuantumOptics.BellTiming.Trap.perfect : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def perfect : Eberhard.Law where
  cell x y a b := if (a ^^ b) == (x && y) then 1 / 2 else 0
  nonneg _ _ _ _ := by split <;> norm_num
  total x y := by cases x <;> cases y <;> norm_num
  alice _ := 1 / 2
  bob _ := 1 / 2
  left x y := by cases x <;> cases y <;> norm_num
  right x y := by cases x <;> cases y <;> norm_num
```

### `PhyslibQuantumOptics.BellTiming.Trap.perfect_win`

The conditional table wins every game, violating the local bound
despite uniform single-station marginals.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.perfect_win :
  PhyslibQuantumOptics.BellTiming.Trap.perfect.winProb = 1 ∧
    ¬PhyslibQuantumOptics.BellTiming.Trap.perfect.IsLocal
```

### `PhyslibQuantumOptics.BellTiming.Trap.postselection`

Double-detection postselection retains 8/16 at every setting
and gives the perfect table from strictly local lists of answers.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.postselection (x y : Bool) :
  PhyslibQuantumOptics.BellTiming.Trap.accepted PhyslibQuantumOptics.BellTiming.Trap.detected x y =
      8 ∧
    ∀ (a b : Bool),
      PhyslibQuantumOptics.BellTiming.Trap.conditional PhyslibQuantumOptics.BellTiming.Trap.detected
          x y a b =
        PhyslibQuantumOptics.BellTiming.Trap.perfect.cell x y a b
```

### `PhyslibQuantumOptics.BellTiming.Trap.coincidence`

A coincidence window retains 12/16 at every setting and produces
the very same perfect table without a single missed detection.

```lean
theorem PhyslibQuantumOptics.BellTiming.Trap.coincidence (x y : Bool) :
  PhyslibQuantumOptics.BellTiming.Trap.accepted PhyslibQuantumOptics.BellTiming.Trap.coincident x
        y =
      12 ∧
    ∀ (a b : Bool),
      PhyslibQuantumOptics.BellTiming.Trap.conditional
          PhyslibQuantumOptics.BellTiming.Trap.coincident x y a b =
        PhyslibQuantumOptics.BellTiming.Trap.perfect.cell x y a b
```
