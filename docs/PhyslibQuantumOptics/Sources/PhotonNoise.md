# Visibility, finite extinction and threshold counters

Module `PhyslibQuantumOptics.Sources.PhotonNoise`, source [`PhyslibQuantumOptics/Sources/PhotonNoise.lean`](../../../PhyslibQuantumOptics/Sources/PhotonNoise.lean).

With probability 1 − v the source replaces the ideal pair by independent
fair bits. Each analyser can then misroute a photon with a fixed probability
e, the same for either input. Conditional on the ideal ports, these two
errors are independent. Finally, each designated output is measured by
a threshold counter with its own efficiency and background.

* `swap_kernel` realises symmetric wrong-port routing as a binary channel.
* `Setup.recorded_score` derives the signed CHSH score including all
  misses. The constant part comes from the two readout biases.
* `Setup.readout_iff` gives the Clauser–Horne test for each ideal score.
* `Setup.no_signal` gives a local control at zero visibility.

These are incoherent, setting-independent channels. They do not include
coherent phase errors. A designated click counts even on a multiple click.

### `PhyslibQuantumOptics.PhotonCHSH.Fair`

Uniform marginals for either choice at each station.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Fair (p : PhyslibQuantumOptics.Eberhard.Law) : Prop
```

Definition:

```lean
def Fair (p : Law) : Prop := ∀ x y, p.alice x = 1 / 2 ∧ p.bob y = 1 / 2
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_fair`

Each polarisation output alone is equiprobable for every Bell state.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_fair (k : PhyslibQuantumOptics.PhotonCHSH.Kind)
  (A B : Bool → ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.Fair (PhyslibQuantumOptics.PhotonCHSH.linear k A B)
```

### `PhyslibQuantumOptics.PhotonCHSH.path_fair`

A single path analyser gives a fair bit at every phase.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_fair (A B : Bool → ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.Fair (PhyslibQuantumOptics.PhotonCHSH.path A B)
```

### `PhyslibQuantumOptics.PhotonCHSH.white`

With probability 1 − v, replace the pair by two independent fair bits.

```lean
def PhyslibQuantumOptics.PhotonCHSH.white (p : PhyslibQuantumOptics.Eberhard.Law) (v : ℝ)
  (hv : v ∈ Set.Icc 0 1) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def white (p : Law) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : Law where
  cell x y a b := v * p.cell x y a b + (1 - v) / 4
  nonneg x y a b := add_nonneg (mul_nonneg hv.1 (p.nonneg ..))
    (div_nonneg (sub_nonneg.mpr hv.2) (by norm_num))
  total x y := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.total]
    simp
    ring
  alice x := v * p.alice x + (1 - v) / 2
  bob y := v * p.bob y + (1 - v) / 2
  left x y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.left]
    simp
    ring
  right x y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.right]
    simp
    ring
```

### `PhyslibQuantumOptics.PhotonCHSH.white_score`

White replacement scales every signed CHSH combination by the retained fraction.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.white_score (p : PhyslibQuantumOptics.Eberhard.Law) (x y : Bool)
  (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.PhotonCHSH.white p v hv).cell x y =
    v * PhyslibQuantumMechanics.Fine.score p.cell x y
```

Hypotheses:

- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.PhotonCHSH.white_fair`

Uniform marginals survive white replacement.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.white_fair {p : PhyslibQuantumOptics.Eberhard.Law}
  (h : PhyslibQuantumOptics.PhotonCHSH.Fair p) (v : ℝ) (hv : v ∈ Set.Icc 0 1) :
  PhyslibQuantumOptics.PhotonCHSH.Fair (PhyslibQuantumOptics.PhotonCHSH.white p v hv)
```

Hypotheses:

- `h : PhyslibQuantumOptics.PhotonCHSH.Fair p`
- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.PhotonCHSH.swap`

A binary channel encoding an independent port swap. These are effective
channel parameters, distinct from the counter used after the splitter.

```lean
def PhyslibQuantumOptics.PhotonCHSH.swap (e : ℝ) (he : e ∈ Set.Icc 0 (1 / 2)) :
  PhyslibQuantumOptics.Eberhard.Counter
```

Definition:

```lean
def swap (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) : Counter where
  eff := (1 - 2 * e) / (1 - e)
  bg := e
  eff_mem := by
    have h : 0 < 1 - e := by linarith [he.2]
    exact ⟨div_nonneg (by linarith [he.2]) h.le, (div_le_iff₀ h).mpr (by linarith [he.1])⟩
  bg_mem := ⟨he.1, by linarith [he.2]⟩
```

### `PhyslibQuantumOptics.PhotonCHSH.swap_gain`

Independent wrong-port routing multiplies a signed bit mean by 1 − 2e.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.swap_gain (e : ℝ) (he : e ∈ Set.Icc 0 (1 / 2)) :
  (PhyslibQuantumOptics.PhotonCHSH.swap e he).gain = 1 - 2 * e
```

Hypotheses:

- `he : e ∈ Set.Icc 0 (1 / 2)`

### `PhyslibQuantumOptics.PhotonCHSH.swap_kernel`

Each incident label reaches the opposite port with probability e.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.swap_kernel (e : ℝ) (he : e ∈ Set.Icc 0 (1 / 2)) (i a : Bool) :
  (PhyslibQuantumOptics.PhotonCHSH.swap e he).kernel i a = if i = a then 1 - e else e
```

Hypotheses:

- `he : e ∈ Set.Icc 0 (1 / 2)`

### `PhyslibQuantumOptics.PhotonCHSH.bias`

Imbalance of a counter on a fair incident bit.

```lean
def PhyslibQuantumOptics.PhotonCHSH.bias (A : PhyslibQuantumOptics.Eberhard.Counter) : ℝ
```

Definition:

```lean
def bias (A : Counter) := 1 - 2 * A.bg - A.gain
```

### `PhyslibQuantumOptics.PhotonCHSH.read_corr`

On fair input bits the readout adds the product of the two counter biases.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.read_corr {p : PhyslibQuantumOptics.Eberhard.Law}
  (hp : PhyslibQuantumOptics.PhotonCHSH.Fair p) (A B : PhyslibQuantumOptics.Eberhard.Counter)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (p.read A B).cell x y =
    PhyslibQuantumOptics.PhotonCHSH.bias A * PhyslibQuantumOptics.PhotonCHSH.bias B +
      A.gain * B.gain * PhyslibQuantumMechanics.Fine.corr p.cell x y
```

Hypotheses:

- `hp : PhyslibQuantumOptics.PhotonCHSH.Fair p`

### `PhyslibQuantumOptics.PhotonCHSH.read_score`

The constant correlation term enters each signed CHSH combination twice.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.read_score {p : PhyslibQuantumOptics.Eberhard.Law}
  (hp : PhyslibQuantumOptics.PhotonCHSH.Fair p) (A B : PhyslibQuantumOptics.Eberhard.Counter)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (p.read A B).cell x y =
    2 * PhyslibQuantumOptics.PhotonCHSH.bias A * PhyslibQuantumOptics.PhotonCHSH.bias B +
      A.gain * B.gain * PhyslibQuantumMechanics.Fine.score p.cell x y
```

Hypotheses:

- `hp : PhyslibQuantumOptics.PhotonCHSH.Fair p`

### `PhyslibQuantumOptics.PhotonCHSH.Setup`

Visibility, two wrong-port probabilities and the actual counters.

```lean
structure PhyslibQuantumOptics.PhotonCHSH.Setup : Type
```

Definition:

```lean
structure Setup where
  /-- Fraction that retains the input law. -/
  v : ℝ
  /-- Alice's routing error. -/
  e : ℝ
  /-- Bob's routing error. -/
  f : ℝ
  hv : v ∈ Set.Icc (0 : ℝ) 1
  he : e ∈ Set.Icc (0 : ℝ) (1 / 2)
  hf : f ∈ Set.Icc (0 : ℝ) (1 / 2)
  /-- Alice's threshold counter. -/
  A : Counter
  /-- Bob's threshold counter. -/
  B : Counter
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.recorded`

The full table of observed bits for each herald.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Setup.recorded (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  (p : PhyslibQuantumOptics.Eberhard.Law) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def recorded (p : Law) : Law :=
  ((white p s.v s.hv).read (swap s.e s.he) (swap s.f s.hf)).read s.A s.B
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.contrast`

Contrast remaining after all four local channels.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Setup.contrast (s : PhyslibQuantumOptics.PhotonCHSH.Setup) : ℝ
```

Definition:

```lean
def contrast : ℝ := s.A.gain * s.B.gain * s.v * (1 - 2 * s.e) * (1 - 2 * s.f)
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.contrast_nonneg`

Misrouting up to one half on either side leaves the contrast nonnegative.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.contrast_nonneg (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  0 ≤ s.contrast
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.score`

Affine transformation from the ideal score to the observed one.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Setup.score (s : PhyslibQuantumOptics.PhotonCHSH.Setup) (z : ℝ) : ℝ
```

Definition:

```lean
def score (z : ℝ) : ℝ := 2 * bias s.A * bias s.B + s.contrast * z
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.monotone`

A larger ideal score cannot lower the recorded score in this model.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.monotone (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  Monotone s.score
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.recorded_score`

Every signed facet with one negative term transforms by the same affine map.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.recorded_score (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  {p : PhyslibQuantumOptics.Eberhard.Law} (hp : PhyslibQuantumOptics.PhotonCHSH.Fair p)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (s.recorded p).cell x y =
    s.score (PhyslibQuantumMechanics.Fine.score p.cell x y)
```

Hypotheses:

- `hp : PhyslibQuantumOptics.PhotonCHSH.Fair p`

### `PhyslibQuantumOptics.PhotonCHSH.Setup.readout_iff`

The recorded Clauser–Horne test is positive exactly when the transformed score exceeds two.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.readout_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  {p : PhyslibQuantumOptics.Eberhard.Law} (hp : PhyslibQuantumOptics.PhotonCHSH.Fair p) :
  0 < (s.recorded p).ch ↔ 2 < s.score (PhyslibQuantumMechanics.Fine.score p.cell false false)
```

Hypotheses:

- `hp : PhyslibQuantumOptics.PhotonCHSH.Fair p`

### `PhyslibQuantumOptics.PhotonCHSH.Setup.no_signal`

The visibility-zero control is local after both stages of independent readout.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.no_signal (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  (p : PhyslibQuantumOptics.Eberhard.Law) (hv : s.v = 0) : (s.recorded p).IsLocal
```

Hypotheses:

- `hv : s.v = 0`
