# A Clauser–Horne test that keeps every trial

Module `PhyslibQuantumOptics.Sources.ClauserHorne`, source [`PhyslibQuantumOptics/Sources/ClauserHorne.lean`](../../../PhyslibQuantumOptics/Sources/ClauserHorne.lean).

Each station has two settings and one designated output. Its bit is true
if that output clicks at least once. A missed trial contributes two false
bits. Counting each trial once gives a normalised law at every setting
pair. The marginals must be independent of the remote setting.

* `Law.local_ch` bounds the Clauser–Horne expression for stochastic
  local responses and a setting-independent hidden-state distribution.
* `Law.ch_eq` writes the same test using only four joint events in the
  Eberhard form, with a negative term for each of the two kinds of
  single detection at the crossed settings.
* `Law.winProb_eq` converts the expression to a game win probability
  when the four setting pairs are equally likely.

These are statements about one trial. Each station can use arbitrary
local detectors and local processing. The condition on the hidden-state
distribution matters even if the four marginal setting frequencies match.

### `PhyslibQuantumOptics.Eberhard.Law`

A binary two-setting table with no signalling. True means that the
designated output clicked. False includes a miss.

```lean
structure PhyslibQuantumOptics.Eberhard.Law : Type
```

Definition:

```lean
structure Law where
  /-- Joint outcome probability given the settings. -/
  cell : Bool → Bool → Bool → Bool → ℝ
  /-- All four outcomes have nonnegative weight. -/
  nonneg : ∀ x y a b, 0 ≤ cell x y a b
  /-- Every trial contributes. -/
  total : ∀ x y, ∑ a, ∑ b, cell x y a b = 1
  /-- Alice's positive probability at each setting. -/
  alice : Bool → ℝ
  /-- Bob's positive probability at each setting. -/
  bob : Bool → ℝ
  /-- Alice's marginal is independent of Bob's setting. -/
  left : ∀ x y, ∑ b, cell x y true b = alice x
  /-- Bob's marginal is independent of Alice's setting. -/
  right : ∀ x y, ∑ a, cell x y a true = bob y
```

### `PhyslibQuantumOptics.Eberhard.Law.alice_mem`

Each marginal probability on Alice's side is between zero and one.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.alice_mem (p : PhyslibQuantumOptics.Eberhard.Law) (x : Bool) :
  p.alice x ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Eberhard.Law.bob_mem`

Each marginal probability on Bob's side is between zero and one.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.bob_mem (p : PhyslibQuantumOptics.Eberhard.Law) (y : Bool) :
  p.bob y ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Eberhard.Law.pairs`

The combination of positive coincidences in the Clauser–Horne test.

```lean
def PhyslibQuantumOptics.Eberhard.Law.pairs (p : PhyslibQuantumOptics.Eberhard.Law) : ℝ
```

Definition:

```lean
def pairs : ℝ :=
  p.cell false false true true + p.cell false true true true +
  p.cell true false true true - p.cell true true true true
```

### `PhyslibQuantumOptics.Eberhard.Law.ch`

The Clauser–Horne expression for two binary settings.

```lean
def PhyslibQuantumOptics.Eberhard.Law.ch (p : PhyslibQuantumOptics.Eberhard.Law) : ℝ
```

Definition:

```lean
def ch : ℝ := p.pairs - p.alice false - p.bob false
```

### `PhyslibQuantumOptics.Eberhard.Law.ch_eq`

Eberhard form. False includes both non-designated outcomes and losses,
so a single click can affect the test.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.ch_eq (p : PhyslibQuantumOptics.Eberhard.Law) :
  p.ch =
    p.cell false false true true - p.cell false true true false - p.cell true false false true -
      p.cell true true true true
```

### `PhyslibQuantumOptics.Eberhard.Law.winProb`

Win probability for uniformly sampled settings. The bits agree
at the first three setting pairs and disagree at the fourth for a win.

```lean
def PhyslibQuantumOptics.Eberhard.Law.winProb (p : PhyslibQuantumOptics.Eberhard.Law) : ℝ
```

Definition:

```lean
def winProb : ℝ :=
  (∑ s : Bool × Bool, ∑ a : Bool, ∑ b : Bool,
    if ((a ^^ b) == (s.1 && s.2)) then p.cell s.1 s.2 a b else 0) / 4
```

### `PhyslibQuantumOptics.Eberhard.Law.winProb_eq`

Half the Clauser–Horne excess is the excess over three quarters.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.winProb_eq (p : PhyslibQuantumOptics.Eberhard.Law) :
  p.winProb = 3 / 4 + p.ch / 2
```

### `PhyslibQuantumOptics.Eberhard.Law.IsLocal`

The same hidden-state measure supplies both local probabilities
and the product of those probabilities at every pair of settings.

```lean
def PhyslibQuantumOptics.Eberhard.Law.IsLocal (p : PhyslibQuantumOptics.Eberhard.Law) : Prop
```

Definition:

```lean
def IsLocal : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Bool → Ω → ℝ),
    (∀ x, AEStronglyMeasurable (A x) μ) ∧ (∀ y, AEStronglyMeasurable (B y) μ) ∧
    (∀ x ω, A x ω ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ω, B y ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, p.alice x = ∫ ω, A x ω ∂μ) ∧ (∀ y, p.bob y = ∫ ω, B y ω ∂μ) ∧
    (∀ x y, p.cell x y true true = ∫ ω, A x ω * B y ω ∂μ)
```

### `PhyslibQuantumOptics.Eberhard.Law.local_of_independent`

Independent outputs at each setting pair give a local model
with just one hidden state, since the marginals are already local.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.local_of_independent (p : PhyslibQuantumOptics.Eberhard.Law)
  (h : ∀ (x y : Bool), p.cell x y true true = p.alice x * p.bob y) : p.IsLocal
```

Hypotheses:

- `h : ∀ (x y : Bool), p.cell x y true true = p.alice x * p.bob y`

### `PhyslibQuantumOptics.Eberhard.Law.point_ch`

Pointwise inequality for a single local response table, allowing
randomised responses with conditionally independent coins.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.point_ch {a b c d : ℝ} (ha : a ∈ Set.Icc 0 1)
  (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) :
  a * c + a * d + b * c - b * d ≤ a + c
```

Hypotheses:

- `ha : a ∈ Set.Icc 0 1`
- `hb : b ∈ Set.Icc 0 1`
- `hc : c ∈ Set.Icc 0 1`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.Law.integrable_response`

Conditional probabilities are integrable against any hidden-state law.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.integrable_response.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ}
  (hf : MeasureTheory.AEStronglyMeasurable f μ) (h : ∀ (ω : Ω), f ω ∈ Set.Icc 0 1) :
  MeasureTheory.Integrable f μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : MeasureTheory.AEStronglyMeasurable f μ`
- `h : ∀ (ω : Ω), f ω ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.Law.local_ch`

Clauser–Horne for arbitrary probability spaces. All four setting
pairs refer to the same hidden-state distribution.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.local_ch (p : PhyslibQuantumOptics.Eberhard.Law) (h : p.IsLocal) :
  p.ch ≤ 0
```

Hypotheses:

- `h : p.IsLocal`

### `PhyslibQuantumOptics.Eberhard.Law.local_win`

Uniform setting pairs give a ceiling of three quarters for local laws.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.local_win (p : PhyslibQuantumOptics.Eberhard.Law)
  (h : p.IsLocal) : p.winProb ≤ 3 / 4
```

Hypotheses:

- `h : p.IsLocal`
