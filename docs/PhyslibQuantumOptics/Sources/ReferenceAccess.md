# Access criterion with finite bosonic phase references

Module `PhyslibQuantumOptics.Sources.ReferenceAccess`, source [`PhyslibQuantumOptics/Sources/ReferenceAccess.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceAccess.lean).

A fixed local phase adjustment aligns the *mean* relative phasor.
This does not use a phase label from the current trial. If both reference
modes include adjacent occupations, nonzero first circular moment is
necessary and sufficient for some legal CHSH violation in this model.
The forward bound covers all binary POVMs. The constructive reverse
direction needs only a phase adjustment and tilted real-plane tests.

### `PhyslibQuantumOptics.Reference.resource_table`

```lean
theorem PhyslibQuantumOptics.Reference.resource_table.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true))
  (x y a b : Bool) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.resource X N M) A B x y a
      b =
    ∑ i,
      X.mass i *
        PhyslibQuantumMechanics.NumberSSR.table
          (PhyslibQuantumOptics.Reference.shared N M (X.phase i) 0) A B x y a b
```

### `PhyslibQuantumOptics.Reference.adjusted`

Polar angles are set independently at each station. The offset is
a calibration chosen before the settings, common to both Alice angles.

```lean
def PhyslibQuantumOptics.Reference.adjusted.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) (δ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def adjusted (δ : ℝ) (A B : Bool → ℝ) : Fine.Table :=
  NumberSSR.table (resource X N M) (offset N δ (test N false A)) (test M true B)
```

### `PhyslibQuantumOptics.Reference.mean_cos`

```lean
theorem PhyslibQuantumOptics.Reference.mean_cos.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (δ : ℝ) :
  ∑ i, X.mass i * Real.cos (X.phase i + δ) = ‖X.mean‖ * Real.cos (X.mean.arg + δ)
```

### `PhyslibQuantumOptics.Reference.strength`

Attenuation from finite occupation support and residual uncertainty.

```lean
def PhyslibQuantumOptics.Reference.strength.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) : ℝ
```

Definition:

```lean
def strength := visibility N * visibility M * ‖X.mean‖
```

### `PhyslibQuantumOptics.Reference.strength_bounds`

```lean
theorem PhyslibQuantumOptics.Reference.strength_bounds.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  PhyslibQuantumOptics.Reference.strength X N M ∈ Set.Ico 0 1
```

### `PhyslibQuantumOptics.Reference.adjusted_table`

```lean
theorem PhyslibQuantumOptics.Reference.adjusted_table.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) (δ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Reference.adjusted X N M δ A B =
    PhyslibQuantumMechanics.Activation.table 1
      (PhyslibQuantumOptics.Reference.strength X N M * Real.cos (X.mean.arg + δ)) A 0 B 0
```

### `PhyslibQuantumOptics.Reference.adjusted_maximum`

Optimal score within the phase-adjusted analyser family.

```lean
theorem PhyslibQuantumOptics.Reference.adjusted_maximum.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  IsGreatest
    {r |
      ∃ δ A B,
        |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Reference.adjusted X N M δ A B)
              false false| =
          r}
    (2 * √(1 + PhyslibQuantumOptics.Reference.strength X N M ^ 2))
```

### `PhyslibQuantumOptics.Reference.resource_iff`

This equivalence quantifies over every local number-preserving
binary POVM. It concerns the specified finite reference states.

```lean
theorem PhyslibQuantumOptics.Reference.resource_iff.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  (∃ A B,
      2 <
        PhyslibQuantumMechanics.Fine.score
          (PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.resource X N M) A
            B)
          false false) ↔
    N ≠ 0 ∧ M ≠ 0 ∧ X.mean ≠ 0
```

### `PhyslibQuantumOptics.Reference.quarter_turn`

At quadrature the original plane misses the coherence. A fixed
quarter-turn restores every aligned cell, including at cut-offs of nine.

```lean
theorem PhyslibQuantumOptics.Reference.quarter_turn (N M : ℕ) (A B : Bool → ℝ) :
  PhyslibQuantumOptics.Reference.table N M (Real.pi / 2) 0 A B ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    PhyslibQuantumMechanics.NumberSSR.table
        (PhyslibQuantumOptics.Reference.shared N M (Real.pi / 2) 0)
        (PhyslibQuantumOptics.Reference.offset N (-(Real.pi / 2))
          (PhyslibQuantumOptics.Reference.test N false A))
        (PhyslibQuantumOptics.Reference.test M true B) =
      PhyslibQuantumOptics.Reference.table N M 0 0 A B
```

### `PhyslibQuantumOptics.Reference.fair_local`

No adjustment can recover the coherence lost to an unobserved fair
sign. This covers arbitrary number-conserving POVMs, including those
that use different axes at different occupations.

```lean
theorem PhyslibQuantumOptics.Reference.fair_local (N M : ℕ)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true)) :
  PhyslibQuantumMechanics.NumberSSR.table
      (PhyslibQuantumOptics.Reference.resource PhyslibQuantumMechanics.Activation.fairFlip N M) A
      B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```
