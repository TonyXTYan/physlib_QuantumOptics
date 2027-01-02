# Independent phase slips in the references

Module `PhyslibQuantumOptics.Sources.ReferenceNoise`, source [`PhyslibQuantumOptics/Sources/ReferenceNoise.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceNoise.lean).

Before the settings are chosen, each station independently adds π to
its reference phase with a fixed probability. The analysers receive no
flag. Averaging the four Born tables multiplies the transverse contrast
by the product of the two phase biases. A fair flip on either side
gives exactly the statistics of two vacuum references in this test.

### `PhyslibQuantumOptics.Reference.slip`

Law of the independent binary error at one station.

```lean
def PhyslibQuantumOptics.Reference.slip (p : ↑(Set.Icc 0 1)) (i : Bool) : ℝ
```

Definition:

```lean
def slip (p : Set.Icc (0 : ℝ) 1) (i : Bool) : ℝ := if i then p.val else 1 - p.val
```

### `PhyslibQuantumOptics.Reference.shift`

A phase change by half a turn reverses the sign of every
odd-occupation amplitude.

```lean
def PhyslibQuantumOptics.Reference.shift (φ : ℝ) (i : Bool) : ℝ
```

Definition:

```lean
def shift (φ : ℝ) (i : Bool) : ℝ := if i then φ + π else φ
```

### `PhyslibQuantumOptics.Reference.noisy`

The record without access to either error bit.

```lean
def PhyslibQuantumOptics.Reference.noisy (N M : ℕ) (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def noisy : Fine.Table := fun x y a b =>
  ∑ i, ∑ j, slip p i * slip q j * table N M (shift φ i) (shift ψ j) A B x y a b
```

### `PhyslibQuantumOptics.Reference.meanCos`

The surviving cosine of the relative phase, averaged over the errors.

```lean
def PhyslibQuantumOptics.Reference.meanCos (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) : ℝ
```

Definition:

```lean
def meanCos : ℝ := (1 - 2 * p.val) * (1 - 2 * q.val) * cos (φ - ψ)
```

### `PhyslibQuantumOptics.Reference.meanCos_bound`

```lean
theorem PhyslibQuantumOptics.Reference.meanCos_bound (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) :
  |PhyslibQuantumOptics.Reference.meanCos φ ψ p q| ≤ 1
```

### `PhyslibQuantumOptics.Reference.noisy_eq`

The effective phase is a parameter of the observed law.
The physical phase takes the four pairs of values in `noisy`.

```lean
theorem PhyslibQuantumOptics.Reference.noisy_eq (N M : ℕ) (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1))
  (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Reference.noisy N M φ ψ p q A B =
    PhyslibQuantumOptics.Reference.table N M
      (Real.arccos (PhyslibQuantumOptics.Reference.meanCos φ ψ p q)) 0 A B
```

### `PhyslibQuantumOptics.Reference.noisy_maximum`

```lean
theorem PhyslibQuantumOptics.Reference.noisy_maximum (N M : ℕ) (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) :
  IsGreatest
    {s |
      ∃ A B,
        |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.noisy N M φ ψ p q A B)
              false false| =
          s}
    (2 *
      √(1 +
          (PhyslibQuantumOptics.Reference.visibility N *
                PhyslibQuantumOptics.Reference.visibility M *
              PhyslibQuantumOptics.Reference.meanCos φ ψ p q) ^
            2))
```

### `PhyslibQuantumOptics.Reference.washed`

A fair random sign at just one station removes the full
transverse contribution to all sixteen probabilities.

```lean
theorem PhyslibQuantumOptics.Reference.washed (N M : ℕ) (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) (A B : Bool → ℝ)
  (h : ↑p = 1 / 2 ∨ ↑q = 1 / 2) :
  PhyslibQuantumOptics.Reference.noisy N M φ ψ p q A B =
    PhyslibQuantumOptics.Reference.table 0 0 0 0 A B
```

Hypotheses:

- `h : ↑p = 1 / 2 ∨ ↑q = 1 / 2`

### `PhyslibQuantumOptics.Reference.noisy_all_local_iff`

A biased flip can reverse the preferred tilt. Only a fair flip
creates a new obstruction to violation within this family.

```lean
theorem PhyslibQuantumOptics.Reference.noisy_all_local_iff (N M : ℕ) (φ ψ : ℝ) (p q : ↑(Set.Icc 0 1)) :
  (∀ (A B : Bool → ℝ),
      PhyslibQuantumOptics.Reference.noisy N M φ ψ p q A B ∈
        PhyslibQuantumMechanics.Fine.localPolytope) ↔
    N = 0 ∨ M = 0 ∨ ↑p = 1 / 2 ∨ ↑q = 1 / 2 ∨ Real.cos (φ - ψ) = 0
```
