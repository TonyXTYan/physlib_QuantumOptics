# Sharing a phase without sharing an entangled reference

Module `PhyslibQuantumOptics.Sources.ReferenceTwirl`, source [`PhyslibQuantumOptics/Sources/ReferenceTwirl.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceTwirl.lean).

Both reference modes undergo the same random phase shift on a finite
grid. This is a classical mixture of products of two normalised local
vectors. The joint signal and reference density then commutes with total
particle number. Every admissible local test has exactly the same law as
at the original pair of phases.

With independent shifts, local number conservation instead forces every
table into the local polytope, for arbitrary number-preserving POVMs.

### `PhyslibQuantumOptics.Reference.count`

Joint reference occupation, excluding the one signal particle.

```lean
def PhyslibQuantumOptics.Reference.count {N M : ℕ}
  (p : PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) : ℕ
```

Definition:

```lean
def count (p : Port N × Port M) : ℕ := p.1.2.val + p.2.2.val
```

### `PhyslibQuantumOptics.Reference.count_lt`

```lean
theorem PhyslibQuantumOptics.Reference.count_lt {N M : ℕ}
  (p : PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) :
  PhyslibQuantumOptics.Reference.count p < N + M + 1
```

### `PhyslibQuantumOptics.Reference.shifted`

```lean
theorem PhyslibQuantumOptics.Reference.shifted {N M : ℕ} (φ ψ θ : ℝ)
  (p : PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) :
  PhyslibQuantumOptics.Reference.ket N M (φ + θ) (ψ + θ) p =
    PhyslibQuantumMechanics.Bragg.ph (↑(PhyslibQuantumOptics.Reference.count p) * θ) *
      PhyslibQuantumOptics.Reference.ket N M φ ψ p
```

### `PhyslibQuantumOptics.Reference.rotate`

```lean
theorem PhyslibQuantumOptics.Reference.rotate (N M : ℕ) (φ ψ θ : ℝ) :
  PhyslibQuantumMechanics.NumberSSR.numberRotation PhyslibQuantumOptics.Reference.count θ *
        PhyslibQuantumOptics.Reference.density N M φ ψ *
      (PhyslibQuantumMechanics.NumberSSR.numberRotation PhyslibQuantumOptics.Reference.count
          θ).conjTranspose =
    PhyslibQuantumOptics.Reference.density N M (φ + θ) (ψ + θ)
```

### `PhyslibQuantumOptics.Reference.shared`

The same uniformly random angle on both reference modes.

```lean
def PhyslibQuantumOptics.Reference.shared (N M : ℕ) (φ ψ : ℝ) :
  Matrix (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M)
    (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) ℂ
```

Definition:

```lean
def shared (N M : ℕ) (φ ψ : ℝ) := twirl count (N + M + 1) (density N M φ ψ)
```

### `PhyslibQuantumOptics.Reference.shared_mixture`

Each term supplies one product of local reference vectors. Only the
angle index is shared. The grid is large enough to avoid aliasing.

```lean
theorem PhyslibQuantumOptics.Reference.shared_mixture (N M : ℕ) (φ ψ : ℝ) :
  PhyslibQuantumOptics.Reference.shared N M φ ψ =
    (↑(N + M + 1))⁻¹ •
      ∑ j,
        PhyslibQuantumOptics.Reference.density N M
          (φ + PhyslibQuantumMechanics.NumberSSR.gridPhase j)
          (ψ + PhyslibQuantumMechanics.NumberSSR.gridPhase j)
```

### `PhyslibQuantumOptics.Reference.shared_positive`

```lean
theorem PhyslibQuantumOptics.Reference.shared_positive (N M : ℕ) (φ ψ : ℝ) :
  (PhyslibQuantumOptics.Reference.shared N M φ ψ).PosSemidef
```

### `PhyslibQuantumOptics.Reference.shared_trace`

```lean
theorem PhyslibQuantumOptics.Reference.shared_trace (N M : ℕ) (φ ψ : ℝ) :
  (PhyslibQuantumOptics.Reference.shared N M φ ψ).trace = 1
```

### `PhyslibQuantumOptics.Reference.shared_conserves`

The complete state respects global particle-number superselection.

```lean
theorem PhyslibQuantumOptics.Reference.shared_conserves (N M : ℕ) (φ ψ : ℝ) :
  Commute
    (PhyslibQuantumMechanics.NumberSSR.number fun p =>
      PhyslibQuantumOptics.Reference.total N false p.1 +
        PhyslibQuantumOptics.Reference.total M true p.2)
    (PhyslibQuantumOptics.Reference.shared N M φ ψ)
```

### `PhyslibQuantumOptics.Reference.shared_table`

Common phase averaging is invisible even to arbitrary allowed tests.

```lean
theorem PhyslibQuantumOptics.Reference.shared_table {N M : ℕ} (φ ψ : ℝ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true)) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.shared N M φ ψ) A B =
    PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.density N M φ ψ) A B
```

### `PhyslibQuantumOptics.Reference.independent`

Two independently averaged reference phases.

```lean
def PhyslibQuantumOptics.Reference.independent (N M : ℕ) (φ ψ : ℝ) :
  Matrix (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M)
    (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) ℂ
```

Definition:

```lean
def independent (N M : ℕ) (φ ψ : ℝ) :=
  dephase (fun p : Port N => p.2.val) (fun q : Port M => q.2.val) (density N M φ ψ)
```

### `PhyslibQuantumOptics.Reference.independent_twirl_eq`

```lean
theorem PhyslibQuantumOptics.Reference.independent_twirl_eq (N M : ℕ) (φ ψ : ℝ) :
  PhyslibQuantumMechanics.NumberSSR.twirl (fun p => ↑p.1.2) (N + 1)
      (PhyslibQuantumMechanics.NumberSSR.twirl (fun p => ↑p.2.2) (M + 1)
        (PhyslibQuantumOptics.Reference.density N M φ ψ)) =
    PhyslibQuantumOptics.Reference.independent N M φ ψ
```

### `PhyslibQuantumOptics.Reference.independent_local`

Once the reference occupations are incoherent, distinct signal
occupations also cannot interfere in any legal experiment.

```lean
theorem PhyslibQuantumOptics.Reference.independent_local {N M : ℕ} (φ ψ : ℝ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true)) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.independent N M φ ψ) A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```
