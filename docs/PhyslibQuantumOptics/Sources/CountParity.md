# Parity from independent threshold gates

Module `PhyslibQuantumOptics.Sources.CountParity`, source [`PhyslibQuantumOptics/Sources/CountParity.lean`](../../../PhyslibQuantumOptics/Sources/CountParity.lean).

Each position has its own gate. A true input supplies one designated
signal, a false input supplies none. A click toggles the output parity,
a blank gate leaves it unchanged. The gates are independent conditional
on the ideal string and have a common efficiency and background.

This describes resolved fluorescence decisions. A single unresolved
threshold detector on the entire ensemble would have a different law.

### `PhyslibQuantumOptics.CountParity.report`

Recursively sum both possible decisions at every gate.

```lean
def PhyslibQuantumOptics.CountParity.report (D : PhyslibQuantumOptics.Eberhard.Counter) :
  List Bool → Bool → ℝ
```

Definition:

```lean
def report : List Bool → Bool → ℝ
  | [], a => if a then 0 else 1
  | i :: l, a => D.kernel i false * report l a + D.kernel i true * report l (!a)
```

### `PhyslibQuantumOptics.CountParity.nonneg`

```lean
theorem PhyslibQuantumOptics.CountParity.nonneg (D : PhyslibQuantumOptics.Eberhard.Counter) (l : List Bool)
  (a : Bool) : 0 ≤ PhyslibQuantumOptics.CountParity.report D l a
```

### `PhyslibQuantumOptics.CountParity.total`

```lean
theorem PhyslibQuantumOptics.CountParity.total (D : PhyslibQuantumOptics.Eberhard.Counter) (l : List Bool) :
  ∑ a, PhyslibQuantumOptics.CountParity.report D l a = 1
```

### `PhyslibQuantumOptics.CountParity.response`

Mean of the reported sign at one position.

```lean
def PhyslibQuantumOptics.CountParity.response (D : PhyslibQuantumOptics.Eberhard.Counter) (i : Bool) : ℝ
```

Definition:

```lean
def response (i : Bool) := 1 - 2 * D.response (if i then 1 else 0)
```

### `PhyslibQuantumOptics.CountParity.moment`

```lean
theorem PhyslibQuantumOptics.CountParity.moment (D : PhyslibQuantumOptics.Eberhard.Counter)
  (l : List Bool) :
  PhyslibQuantumOptics.CountParity.report D l false -
      PhyslibQuantumOptics.CountParity.report D l true =
    (List.map (PhyslibQuantumOptics.CountParity.response D) l).prod
```

### `PhyslibQuantumOptics.CountParity.report_eq`

```lean
theorem PhyslibQuantumOptics.CountParity.report_eq (D : PhyslibQuantumOptics.Eberhard.Counter)
  (l : List Bool) (a : Bool) :
  PhyslibQuantumOptics.CountParity.report D l a =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a *
          (List.map (PhyslibQuantumOptics.CountParity.response D) l).prod) /
      2
```

### `PhyslibQuantumOptics.CountParity.perm`

Exchangeability of resolved gates is a consequence of the model.

```lean
theorem PhyslibQuantumOptics.CountParity.perm (D : PhyslibQuantumOptics.Eberhard.Counter) {l r : List Bool}
  (h : l.Perm r) (a : Bool) :
  PhyslibQuantumOptics.CountParity.report D l a = PhyslibQuantumOptics.CountParity.report D r a
```

Hypotheses:

- `h : l.Perm r`

### `PhyslibQuantumOptics.CountParity.kernel`

k designated signals among N positions, with k ≤ N in applications.

```lean
def PhyslibQuantumOptics.CountParity.kernel (D : PhyslibQuantumOptics.Eberhard.Counter) (N k : ℕ)
  (a : Bool) : ℝ
```

Definition:

```lean
def kernel (N k : ℕ) (a : Bool) : ℝ :=
  report D (List.replicate k true ++ List.replicate (N-k) false) a
```

### `PhyslibQuantumOptics.CountParity.kernel_eq`

```lean
theorem PhyslibQuantumOptics.CountParity.kernel_eq (D : PhyslibQuantumOptics.Eberhard.Counter) (N k : ℕ)
  (a : Bool) :
  PhyslibQuantumOptics.CountParity.kernel D N k a =
    (1 +
        PhyslibQuantumMechanics.Circuit.sign a *
          (PhyslibQuantumOptics.CountParity.response D true ^ k *
            PhyslibQuantumOptics.CountParity.response D false ^ (N - k))) /
      2
```

### `PhyslibQuantumOptics.CountParity.bias`

A fair random input sign gives this output mean.

```lean
def PhyslibQuantumOptics.CountParity.bias (D : PhyslibQuantumOptics.Eberhard.Counter) : ℝ
```

Definition:

```lean
def bias : ℝ := 1 - 2 * D.bg - D.gain
```

### `PhyslibQuantumOptics.CountParity.response_sum`

```lean
theorem PhyslibQuantumOptics.CountParity.response_sum (D : PhyslibQuantumOptics.Eberhard.Counter) :
  (PhyslibQuantumOptics.CountParity.response D true +
        PhyslibQuantumOptics.CountParity.response D false) /
      2 =
    PhyslibQuantumOptics.CountParity.bias D
```

### `PhyslibQuantumOptics.CountParity.response_difference`

```lean
theorem PhyslibQuantumOptics.CountParity.response_difference (D : PhyslibQuantumOptics.Eberhard.Counter) :
  (-PhyslibQuantumOptics.CountParity.response D true +
        PhyslibQuantumOptics.CountParity.response D false) /
      2 =
    D.gain
```

### `PhyslibQuantumOptics.CountParity.gain_mem`

```lean
theorem PhyslibQuantumOptics.CountParity.gain_mem (D : PhyslibQuantumOptics.Eberhard.Counter) :
  D.gain ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.CountParity.bias_gain_le`

```lean
theorem PhyslibQuantumOptics.CountParity.bias_gain_le (D : PhyslibQuantumOptics.Eberhard.Counter) :
  |PhyslibQuantumOptics.CountParity.bias D| + D.gain ≤ 1
```

### `PhyslibQuantumOptics.CountParity.clean`

With zero background the bias is the probability of missing the
designated signal, while the transverse gain equals the efficiency.

```lean
theorem PhyslibQuantumOptics.CountParity.clean (p : ↑(Set.Icc 0 1)) :
  PhyslibQuantumOptics.CountParity.bias (PhyslibQuantumOptics.Eberhard.Counter.clean ↑p ⋯) =
      1 - ↑p ∧
    (PhyslibQuantumOptics.Eberhard.Counter.clean ↑p ⋯).gain = ↑p
```

### `PhyslibQuantumOptics.CountParity.blind`

A blind counter without background returns even on every string.

```lean
theorem PhyslibQuantumOptics.CountParity.blind (N k : ℕ) (a : Bool) :
  PhyslibQuantumOptics.CountParity.kernel (PhyslibQuantumOptics.Eberhard.Counter.clean 0 ⋯) N k a =
    if a = true then 0 else 1
```
