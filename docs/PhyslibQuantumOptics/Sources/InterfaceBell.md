# A calibrated atom–photon CHSH design

Module `PhyslibQuantumOptics.Sources.InterfaceBell`, source [`PhyslibQuantumOptics/Sources/InterfaceBell.lean`](../../../PhyslibQuantumOptics/Sources/InterfaceBell.lean).

* `source` realises any branching fraction and any overlap of the two
  residual modes, with explicit amplitudes on two orthogonal records.
* `ideal_eq` identifies the balanced, indistinguishable limit with the
  standard quantum circuit at all sixteen cells.
* `robust` gives a win floor for arbitrary residual modes at known
  fidelity and fixed independent readouts.
* `design_win` verifies a concrete imbalanced source with imperfect
  overlap, atomic survival, discrimination, optical loss and background.

These are population predictions per herald. They assume no setting
dependence in heralding or readout calibration.

### `PhyslibQuantumOptics.Interface.firstMode`

Branch zero emits into the first residual mode.

```lean
def PhyslibQuantumOptics.Interface.firstMode (p : ↑(Set.Icc 0 1)) : EuclideanSpace ℂ (Fin 2)
```

Definition:

```lean
def firstMode : EuclideanSpace ℂ (Fin 2) := !₂[(√p.val : ℂ), 0]
```

### `PhyslibQuantumOptics.Interface.secondMode`

Branch one has amplitude overlap r with that mode.

```lean
def PhyslibQuantumOptics.Interface.secondMode (p r : ↑(Set.Icc 0 1)) : EuclideanSpace ℂ (Fin 2)
```

Definition:

```lean
def secondMode : EuclideanSpace ℂ (Fin 2) :=
  !₂[(↑(√(1 - p.val) * r.val) : ℂ), ↑(√(1 - p.val) * √(1 - r.val^2))]
```

### `PhyslibQuantumOptics.Interface.populations`

```lean
theorem PhyslibQuantumOptics.Interface.populations (p r : ↑(Set.Icc 0 1)) :
  ‖PhyslibQuantumOptics.Interface.firstMode p‖ ^ 2 = ↑p ∧
    ‖PhyslibQuantumOptics.Interface.secondMode p r‖ ^ 2 = 1 - ↑p
```

### `PhyslibQuantumOptics.Interface.cross`

```lean
theorem PhyslibQuantumOptics.Interface.cross (p r : ↑(Set.Icc 0 1)) :
  inner ℂ (PhyslibQuantumOptics.Interface.firstMode p)
      (PhyslibQuantumOptics.Interface.secondMode p r) =
    ↑(√↑p * √(1 - ↑p) * ↑r)
```

### `PhyslibQuantumOptics.Interface.source`

A concrete realisation, including zero-weight branches.

```lean
def PhyslibQuantumOptics.Interface.source (p r : ↑(Set.Icc 0 1)) :
  PhyslibQuantumOptics.Interface.State (EuclideanSpace ℂ (Fin 2))
```

Definition:

```lean
def source : State (EuclideanSpace ℂ (Fin 2)) where
  u := firstMode p
  v := secondMode p r
  total := by rw [(populations p r).1, (populations p r).2]; ring
  aligned := by
    rw [cross, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) r.property.1
```

### `PhyslibQuantumOptics.Interface.contrast`

```lean
theorem PhyslibQuantumOptics.Interface.contrast (p r : ↑(Set.Icc 0 1)) :
  (PhyslibQuantumOptics.Interface.source p r).contrast = 2 * (√↑p * √(1 - ↑p) * ↑r)
```

### `PhyslibQuantumOptics.Interface.perfect`

A perfectly efficient optical receiver without background.

```lean
def PhyslibQuantumOptics.Interface.perfect : PhyslibQuantumOptics.Eberhard.Counter
```

Definition:

```lean
def perfect : Counter := Counter.clean 1 (by simp)
```

### `PhyslibQuantumOptics.Interface.perfect_eq`

```lean
theorem PhyslibQuantumOptics.Interface.perfect_eq :
  PhyslibQuantumOptics.Interface.receiver PhyslibQuantumOptics.Interface.perfect =
    PhyslibQuantumMechanics.AtomicBell.Readout.ideal
```

### `PhyslibQuantumOptics.Interface.ideal`

Equal branching, no residual record, perfect readouts.

```lean
def PhyslibQuantumOptics.Interface.ideal : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def ideal : Fine.Table :=
  standard (source ⟨1 / 2, by constructor <;> norm_num⟩ ⟨1, by simp⟩) .ideal perfect
```

### `PhyslibQuantumOptics.Interface.ideal_eq`

```lean
theorem PhyslibQuantumOptics.Interface.ideal_eq :
  PhyslibQuantumOptics.Interface.ideal = PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumOptics.Interface.control`

With perfectly legible residual records, even the same readout
and branching ratio give a local table.

```lean
theorem PhyslibQuantumOptics.Interface.control (p : ↑(Set.Icc 0 1))
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter) :
  PhyslibQuantumOptics.Interface.standard (PhyslibQuantumOptics.Interface.source p ⟨0, ⋯⟩) R D ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.Interface.detector`

A 96% efficient port with one background trigger per thousand
gates on average.

```lean
def PhyslibQuantumOptics.Interface.detector : PhyslibQuantumOptics.Eberhard.Counter
```

Definition:

```lean
def detector : Counter :=
  ⟨96 / 100, 1 / 1000, by constructor <;> norm_num, by constructor <;> norm_num⟩
```

### `PhyslibQuantumOptics.Interface.robust`

Use the same 99% atom survival and 98% bright and 1% dark
discrimination calibration as the ion design.

```lean
theorem PhyslibQuantumOptics.Interface.robust.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (hf : 99 / 100 ≤ s.fidelity) :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game
      (PhyslibQuantumOptics.Interface.standard s PhyslibQuantumMechanics.IonBell.readout
        PhyslibQuantumOptics.Interface.detector)
```

Hypotheses:

- `hf : 99 / 100 ≤ s.fidelity`

### `PhyslibQuantumOptics.Interface.imbalanced`

Branching 45:55 with 99% overlap amplitude.

```lean
def PhyslibQuantumOptics.Interface.imbalanced :
  PhyslibQuantumOptics.Interface.State (EuclideanSpace ℂ (Fin 2))
```

Definition:

```lean
def imbalanced : State (EuclideanSpace ℂ (Fin 2)) :=
  source ⟨45 / 100, by constructor <;> norm_num⟩ ⟨99 / 100, by constructor <;> norm_num⟩
```

### `PhyslibQuantumOptics.Interface.design_fidelity`

```lean
theorem PhyslibQuantumOptics.Interface.design_fidelity :
  99 / 100 ≤ PhyslibQuantumOptics.Interface.imbalanced.fidelity
```

### `PhyslibQuantumOptics.Interface.design`

Every emitted pair is scored, including a simultaneous miss.

```lean
def PhyslibQuantumOptics.Interface.design : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def design : Fine.Table := standard imbalanced IonBell.readout detector
```

### `PhyslibQuantumOptics.Interface.design_valid`

```lean
theorem PhyslibQuantumOptics.Interface.design_valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumOptics.Interface.design
```

### `PhyslibQuantumOptics.Interface.design_win`

```lean
theorem PhyslibQuantumOptics.Interface.design_win :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumOptics.Interface.design
```
