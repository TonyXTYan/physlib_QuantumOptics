# Relative phase as a resource for a single shared particle

Module `PhyslibQuantumOptics.Sources.ReferenceResource`, source [`PhyslibQuantumOptics/Sources/ReferenceResource.lean`](../../../PhyslibQuantumOptics/Sources/ReferenceResource.lean).

A random relative phase with any finite distribution precedes the
common phase average. No phase label reaches either analyser. If the
first circular moment is zero, all legal local measurements are
classical on this state. Even a phase law with large higher moments
then gives no access to the one-particle coherence.

### `PhyslibQuantumOptics.Reference.resource`

A mixture over the relative phase, with each component globally invariant.

```lean
def PhyslibQuantumOptics.Reference.resource.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  Matrix (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M)
    (PhyslibQuantumOptics.Reference.Port N × PhyslibQuantumOptics.Reference.Port M) ℂ
```

Definition:

```lean
def resource (N M : ℕ) :=
  ∑ i, X.mass i • shared N M (X.phase i) 0
```

### `PhyslibQuantumOptics.Reference.resource_positive`

```lean
theorem PhyslibQuantumOptics.Reference.resource_positive.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  (PhyslibQuantumOptics.Reference.resource X N M).PosSemidef
```

### `PhyslibQuantumOptics.Reference.resource_trace`

```lean
theorem PhyslibQuantumOptics.Reference.resource_trace.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  (PhyslibQuantumOptics.Reference.resource X N M).trace = 1
```

### `PhyslibQuantumOptics.Reference.resource_conserves`

```lean
theorem PhyslibQuantumOptics.Reference.resource_conserves.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) (N M : ℕ) :
  Commute
    (PhyslibQuantumMechanics.NumberSSR.number fun p =>
      PhyslibQuantumOptics.Reference.total N false p.1 +
        PhyslibQuantumOptics.Reference.total M true p.2)
    (PhyslibQuantumOptics.Reference.resource X N M)
```

### `PhyslibQuantumOptics.Reference.resource_local`

A missing reference or zero first moment removes every off-diagonal
entry that could contribute under local number conservation.

```lean
theorem PhyslibQuantumOptics.Reference.resource_local.{u_1} {ι : Type u_1} [Fintype ι]
  (X : PhyslibQuantumMechanics.Activation.PhaseLaw ι) {N M : ℕ} (hz : N = 0 ∨ M = 0 ∨ X.mean = 0)
  (A : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total N false))
  (B : PhyslibQuantumMechanics.NumberSSR.Test (PhyslibQuantumOptics.Reference.total M true)) :
  PhyslibQuantumMechanics.NumberSSR.table (PhyslibQuantumOptics.Reference.resource X N M) A B ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `hz : N = 0 ∨ M = 0 ∨ X.mean = 0`
