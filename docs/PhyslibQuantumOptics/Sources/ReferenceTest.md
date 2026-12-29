# A finite phase reference for a single delocalised particle

Module `PhyslibQuantumOptics.Sources.ReferenceTest`, source [`PhyslibQuantumOptics/Sources/ReferenceTest.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceTest.lean).

A station has one signal mode with zero or one particle and a reference
mode with at most N particles. The local analyser mixes only states of
the same total occupation. In each two-dimensional sector it measures a
rotated basis. On the two singletons it uses the corresponding column's
probabilities as a local coin. Every trial has a binary outcome.

Alice labels the signal by its occupation and Bob uses the opposite
labels. Equal labels then describe the two branches of one particle,
shared equally between the stations. For fixed phases the two reference
vectors enter as a product. The model assumes ideal sector control.

### `PhyslibQuantumOptics.Reference.Port`

Logical signal label and physical reference occupation.

```lean
abbrev PhyslibQuantumOptics.Reference.Port (N : ℕ) : Type
```

Definition:

```lean
abbrev Port (N : ℕ) := Bool × Fin (N + 1)
```

### `PhyslibQuantumOptics.Reference.total`

Total local occupation. Bob reverses the signal labels.

```lean
def PhyslibQuantumOptics.Reference.total (N : ℕ) (reverse : Bool)
  (i : PhyslibQuantumOptics.Reference.Port N) : ℕ
```

Definition:

```lean
def total (N : ℕ) (reverse : Bool) (i : Port N) : ℕ :=
  i.2.val + (if i.1 = reverse then 0 else 1)
```

### `PhyslibQuantumOptics.Reference.flat`

A flat superposition of the occupations from zero to N.

```lean
def PhyslibQuantumOptics.Reference.flat (N : ℕ) (φ : ℝ) (n : Fin (N + 1)) : ℂ
```

Definition:

```lean
def flat (N : ℕ) (φ : ℝ) (n : Fin (N + 1)) : ℂ :=
  ((√((N : ℝ) + 1))⁻¹ : ℝ) * ph (n.val * φ)
```

### `PhyslibQuantumOptics.Reference.flat_norm`

```lean
theorem PhyslibQuantumOptics.Reference.flat_norm (N : ℕ) (φ : ℝ) (n : Fin (N + 1)) :
  Complex.normSq (PhyslibQuantumOptics.Reference.flat N φ n) = (↑N + 1)⁻¹
```

### `PhyslibQuantumOptics.Reference.flat_unit`

```lean
theorem PhyslibQuantumOptics.Reference.flat_unit (N : ℕ) (φ : ℝ) :
  ∑ n, Complex.normSq (PhyslibQuantumOptics.Reference.flat N φ n) = 1
```

### `PhyslibQuantumOptics.Reference.ket`

The signal is (|01⟩ + |10⟩)/√2 in physical occupations.
Its amplitude multiplies one reference amplitude per station.

```lean
def PhyslibQuantumOptics.Reference.ket (N M : ℕ) (φ ψ : ℝ)
  (i : PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) : ℂ
```

Definition:

```lean
def ket (N M : ℕ) (φ ψ : ℝ) (i : Port N × Port M) : ℂ :=
  if i.1.1 = i.2.1 then ((√2 / 2 : ℝ) : ℂ) * flat N φ i.1.2 * flat M ψ i.2.2 else 0
```

### `PhyslibQuantumOptics.Reference.density`

Joint signal and reference density at fixed phases.

```lean
def PhyslibQuantumOptics.Reference.density (N M : ℕ) (φ ψ : ℝ) :
  Matrix (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M)
    (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) ℂ
```

Definition:

```lean
def density (N M : ℕ) (φ ψ : ℝ) := vecMulVec (ket N M φ ψ) (star (ket N M φ ψ))
```

### `PhyslibQuantumOptics.Reference.density_positive`

```lean
theorem PhyslibQuantumOptics.Reference.density_positive (N M : ℕ) (φ ψ : ℝ) :
  (PhyslibQuantumOptics.Reference.density N M φ ψ).PosSemidef
```

### `PhyslibQuantumOptics.Reference.density_trace`

```lean
theorem PhyslibQuantumOptics.Reference.density_trace (N M : ℕ) (φ ψ : ℝ) :
  (PhyslibQuantumOptics.Reference.density N M φ ψ).trace = 1
```

### `PhyslibQuantumOptics.Reference.kraus`

Record the local total and one bit. The analyser row is restricted
to the columns present at that total, including the boundary sectors.

```lean
def PhyslibQuantumOptics.Reference.kraus (N : ℕ) (reverse : Bool) (θ : ℝ) (a : Bool) :
  Matrix (Fin (N + 2)) (PhyslibQuantumOptics.Reference.Port N) ℂ
```

Definition:

```lean
def kraus (N : ℕ) (reverse : Bool) (θ : ℝ) (a : Bool) :
    Matrix (Fin (N + 2)) (Port N) ℂ :=
  of fun k i => if k.val = total N reverse i then
    Circuit.analyser θ 0 (Circuit.index a) (Circuit.index i.1) else 0
```

### `PhyslibQuantumOptics.Reference.kraus_effect`

```lean
theorem PhyslibQuantumOptics.Reference.kraus_effect (N : ℕ) (reverse : Bool) (θ : ℝ) (a : Bool)
  (i j : PhyslibQuantumOptics.Reference.Port N) :
  ((PhyslibQuantumOptics.Reference.kraus N reverse θ a).conjTranspose *
        PhyslibQuantumOptics.Reference.kraus N reverse θ a)
      i j =
    if
        PhyslibQuantumOptics.Reference.total N reverse i =
          PhyslibQuantumOptics.Reference.total N reverse j then
      (starRingEnd ℂ)
          (PhyslibQuantumMechanics.Circuit.analyser θ 0 (PhyslibQuantumMechanics.Circuit.index a)
            (PhyslibQuantumMechanics.Circuit.index i.1)) *
        PhyslibQuantumMechanics.Circuit.analyser θ 0 (PhyslibQuantumMechanics.Circuit.index a)
          (PhyslibQuantumMechanics.Circuit.index j.1)
    else 0
```

### `PhyslibQuantumOptics.Reference.test`

A pair of local binary POVMs satisfying the number superselection rule.

```lean
def PhyslibQuantumOptics.Reference.test (N : ℕ) (reverse : Bool) (A : Bool → ℝ) :
  PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N reverse)
```

Definition:

```lean
def test (N : ℕ) (reverse : Bool) (A : Bool → ℝ) : NumberSSR.Test (total N reverse) where
  effect x a := (kraus N reverse (A x) a)ᴴ * kraus N reverse (A x) a
  positive _ _ := posSemidef_conjTranspose_mul_self _
  complete x := by
    ext i j
    simp only [Matrix.sum_apply, kraus_effect, ← Finset.ite_sum_zero, columns, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    rw [ite_eq_right h]
    split
    · apply ite_eq_right
      intro hs
      exact h (Prod.ext hs (Fin.ext (by unfold total at *; grind)))
    · rfl
  conserves _ _ := NumberSSR.commute_iff.mpr fun i j h => by rw [kraus_effect, ite_eq_right h]
```
