# Two unequal threshold counters with background

Module `PhyslibQuantumOptics.Sources.BellReadout`, source [`PhyslibQuantumOptics/Sources/BellReadout.lean`](../../../PhyslibQuantumOptics/Sources/BellReadout.lean).

A designated photon survives with probability η. Independently there is
at least one background count with probability d. A positive bit means
at least one of these events occurs. Applying the two binary channels
independently gives the entire reported law, including the double miss.

* `Law.read_ch` separates the background-free Clauser–Horne expression
  from the cost of accidental counts. It permits different efficiencies
  and backgrounds on the two arms.
* `Law.no_violation` excludes a positive result for every binary
  no-signalling input when 3ηAηB ≤ ηA + ηB. This includes equal
  efficiencies at or below two thirds.
* `Law.read_local` shows that these independent channels preserve
  locality even when their efficiencies and backgrounds differ.

The model describes at most one signal photon per arm and an arbitrary
number of independent background counts per gate through the probability
of any such counts. It assumes the same parameters at both settings of
each station. Loss can include a failure to register a photon in the gate.

### `PhyslibQuantumOptics.Eberhard.Counter`

Efficiency for an incident designated photon and probability of
at least one unrelated count during the gate.

```lean
structure PhyslibQuantumOptics.Eberhard.Counter : Type
```

Definition:

```lean
structure Counter where
  /-- Efficiency. -/
  eff : ℝ
  /-- Background probability. -/
  bg : ℝ
  /-- The efficiency is a probability. -/
  eff_mem : eff ∈ Set.Icc (0 : ℝ) 1
  /-- The background is a probability. -/
  bg_mem : bg ∈ Set.Icc (0 : ℝ) 1
```

### `PhyslibQuantumOptics.Eberhard.Counter.clean`

A detector with no background.

```lean
def PhyslibQuantumOptics.Eberhard.Counter.clean (η : ℝ) (h : η ∈ Set.Icc 0 1) :
  PhyslibQuantumOptics.Eberhard.Counter
```

Definition:

```lean
def clean (η : ℝ) (h : η ∈ Set.Icc (0 : ℝ) 1) : Counter :=
  ⟨η, 0, h, by simp⟩
```

### `PhyslibQuantumOptics.Eberhard.Counter.gain`

Extra click probability attributable to the signal.

```lean
def PhyslibQuantumOptics.Eberhard.Counter.gain (D : PhyslibQuantumOptics.Eberhard.Counter) : ℝ
```

Definition:

```lean
def gain : ℝ := (1 - D.bg) * D.eff
```

### `PhyslibQuantumOptics.Eberhard.Counter.response`

Output click probability given a signal probability p.
Only a signal in a background-free gate can add a positive bit.

```lean
def PhyslibQuantumOptics.Eberhard.Counter.response (D : PhyslibQuantumOptics.Eberhard.Counter) (p : ℝ) :
  ℝ
```

Definition:

```lean
def response (p : ℝ) : ℝ := D.bg + D.gain * p
```

### `PhyslibQuantumOptics.Eberhard.Counter.response_mem`

The response is a probability at every admissible input.

```lean
theorem PhyslibQuantumOptics.Eberhard.Counter.response_mem (D : PhyslibQuantumOptics.Eberhard.Counter)
  {p : ℝ} (hp : p ∈ Set.Icc 0 1) : D.response p ∈ Set.Icc 0 1
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.Counter.kernel`

Conditional probability of the observed bit given the ideal bit.

```lean
def PhyslibQuantumOptics.Eberhard.Counter.kernel (D : PhyslibQuantumOptics.Eberhard.Counter)
  (i a : Bool) : ℝ
```

Definition:

```lean
def kernel (i a : Bool) : ℝ :=
  let q := D.response (if i then 1 else 0)
  if a then q else 1 - q
```

### `PhyslibQuantumOptics.Eberhard.Counter.nonneg`

Both outcomes have nonnegative probability.

```lean
theorem PhyslibQuantumOptics.Eberhard.Counter.nonneg (D : PhyslibQuantumOptics.Eberhard.Counter)
  (i a : Bool) : 0 ≤ D.kernel i a
```

### `PhyslibQuantumOptics.Eberhard.Counter.total`

The channel retains every trial.

```lean
theorem PhyslibQuantumOptics.Eberhard.Counter.total (D : PhyslibQuantumOptics.Eberhard.Counter) (i : Bool) :
  ∑ a, D.kernel i a = 1
```

### `PhyslibQuantumOptics.Eberhard.Counter.average`

Average response on a normalised input mass function.

```lean
theorem PhyslibQuantumOptics.Eberhard.Counter.average (D : PhyslibQuantumOptics.Eberhard.Counter)
  (w : Bool → ℝ) (hw : ∑ i, w i = 1) : ∑ i, w i * D.kernel i true = D.response (w true)
```

Hypotheses:

- `hw : ∑ i, w i = 1`

### `PhyslibQuantumOptics.Eberhard.Law.observed`

Two independent local detector channels acting on one trial.

```lean
def PhyslibQuantumOptics.Eberhard.Law.observed (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) (x y a b : Bool) : ℝ
```

Definition:

```lean
def observed (x y a b : Bool) : ℝ :=
  ∑ i, ∑ j, p.cell x y i j * A.kernel i a * B.kernel j b
```

### `PhyslibQuantumOptics.Eberhard.Law.read`

The measured table is normalised, nonnegative and has local
marginals given by the two single-counter responses.

```lean
def PhyslibQuantumOptics.Eberhard.Law.read (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def read : Law where
  cell := p.observed A B
  nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (p.nonneg ..) (A.nonneg ..)) (B.nonneg ..)
  total x y := by
    simp_rw [p.sum_b]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Counter.total, mul_one, p.total]
  alice x := A.response (p.alice x)
  bob y := B.response (p.bob y)
  left x y := by
    rw [p.sum_b, A.average _ (p.total x y), p.left]
  right x y := by
    rw [p.sum_a, B.average _ (by rw [Finset.sum_comm, p.total]), p.right]
```

### `PhyslibQuantumOptics.Eberhard.Law.read_joint`

A reported coincidence can originate in the background on both
sides, a signal on one side, or signals on both.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.read_joint (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) (x y : Bool) :
  (p.read A B).cell x y true true =
    A.bg * B.bg + A.gain * B.bg * p.alice x + A.bg * B.gain * p.bob y +
      A.gain * B.gain * p.cell x y true true
```

### `PhyslibQuantumOptics.Eberhard.Law.loss`

Clauser–Horne with loss alone at efficiencies u and v.

```lean
def PhyslibQuantumOptics.Eberhard.Law.loss (p : PhyslibQuantumOptics.Eberhard.Law) (u v : ℝ) : ℝ
```

Definition:

```lean
def loss (u v : ℝ) : ℝ := u * v * p.pairs - u * p.alice false - v * p.bob false
```

### `PhyslibQuantumOptics.Eberhard.Law.read_ch`

Independent background clicks mix the loss-only score with the two
nonpositive scores of an always-clicking station. If both stations always
click the score is zero.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.read_ch (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  (p.read A B).ch =
    (1 - A.bg) * (1 - B.bg) * p.loss A.eff B.eff - A.bg * (1 - B.bg) * (1 - B.eff * p.bob false) -
      (1 - A.bg) * B.bg * (1 - A.eff * p.alice false)
```

### `PhyslibQuantumOptics.Eberhard.Law.clean_ch`

In the absence of background the pair terms lose both efficiencies
and the single terms lose only the efficiency of their own detector.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.clean_ch (p : PhyslibQuantumOptics.Eberhard.Law) {u v : ℝ}
  (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
  (p.read (PhyslibQuantumOptics.Eberhard.Counter.clean u hu)
        (PhyslibQuantumOptics.Eberhard.Counter.clean v hv)).ch =
    p.loss u v
```

Hypotheses:

- `hu : u ∈ Set.Icc 0 1`
- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.Law.pairs_upper`

Each positive coincidence is bounded by a corresponding single rate.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.pairs_upper (p : PhyslibQuantumOptics.Eberhard.Law) :
  p.pairs ≤ min (p.alice false) (p.bob false) + p.alice false + p.bob false
```

### `PhyslibQuantumOptics.Eberhard.Law.background_iff`

An exact budget for unequal backgrounds. Each background odds
ratio is weighted by the probability of no detected signal on the
opposite arm. A detector that always fires is excluded here.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.background_iff (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) (ha : A.bg < 1) (hb : B.bg < 1) :
  0 < (p.read A B).ch ↔
    A.bg / (1 - A.bg) * (1 - B.eff * p.bob false) +
        B.bg / (1 - B.bg) * (1 - A.eff * p.alice false) <
      p.loss A.eff B.eff
```

Hypotheses:

- `ha : A.bg < 1`
- `hb : B.bg < 1`

### `PhyslibQuantumOptics.Eberhard.Law.loss_upper`

An asymmetric efficiency bound valid for every binary no-signalling source.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.loss_upper (p : PhyslibQuantumOptics.Eberhard.Law) {u v : ℝ}
  (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
  p.loss u v ≤ (3 * u * v - u - v) * min (p.alice false) (p.bob false)
```

Hypotheses:

- `hu : u ∈ Set.Icc 0 1`
- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.Law.read_upper`

The two background terms in the reported score can only subtract
from the no-background term multiplied by the quiet fraction.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.read_upper (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  (p.read A B).ch ≤ (1 - A.bg) * (1 - B.bg) * p.loss A.eff B.eff
```

### `PhyslibQuantumOptics.Eberhard.Law.no_violation`

No binary no-signalling input violates this inequality at or below
the efficiency boundary, even with independent background.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.no_violation (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) (h : 3 * A.eff * B.eff ≤ A.eff + B.eff) :
  (p.read A B).ch ≤ 0
```

Hypotheses:

- `h : 3 * A.eff * B.eff ≤ A.eff + B.eff`

### `PhyslibQuantumOptics.Eberhard.Law.read_local`

Independent local readout preserves a common hidden-state model.
The conclusion also covers imperfect efficiency and spurious clicks.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.read_local (p : PhyslibQuantumOptics.Eberhard.Law)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) (h : p.IsLocal) : (p.read A B).IsLocal
```

Hypotheses:

- `h : p.IsLocal`
