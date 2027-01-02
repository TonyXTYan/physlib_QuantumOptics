# An atom entangled with a single emitted photon

Module `PhyslibQuantumOptics.Sources.InterfaceState`, source [`PhyslibQuantumOptics/Sources/InterfaceState.lean`](../../../PhyslibQuantumOptics/Sources/InterfaceState.lean).

The two decay channels end in orthogonal atomic levels and orthogonal
photonic qubit modes. The residual mode, for example frequency or atomic
motion, can retain which-channel information. The amplitudes of the
branches |00⟩ and |11⟩ are vectors in the same residual Hilbert space.
We assume one emission per herald. Neither branch may be discarded.

* `compensate` aligns the branch phase, including at zero overlap.
* `visibility` separates branching imbalance from residual distinguishability.
* `fidelity_eq` computes the squared fidelity with Φ⁺ after alignment.
* `probability` gives every joint probability for arbitrary spin and
  two-mode projective axes.

### `PhyslibQuantumOptics.Interface.State`

Phase-corrected emission amplitudes including the branch weights.

```lean
structure PhyslibQuantumOptics.Interface.State.{u_1} (H : Type u_1) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] : Type u_1
```

Definition:

```lean
structure State (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  u : H
  v : H
  total : ‖u‖^2 + ‖v‖^2 = 1
  aligned : ⟪u, v⟫ = (‖⟪u, v⟫‖ : ℂ)
```

### `PhyslibQuantumOptics.Interface.compensate`

A known relative phase can be removed by a local phase on port
one. If the residual records are orthogonal the phase is immaterial.

```lean
def PhyslibQuantumOptics.Interface.compensate.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (u v : H) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
  PhyslibQuantumOptics.Interface.State H
```

Definition:

```lean
def compensate (u v : H) (h : ‖u‖^2 + ‖v‖^2 = 1) : State H where
  u := u
  v := ph (-Complex.arg ⟪u,v⟫) • v
  total := by rw [norm_smul, ph, Complex.norm_exp_ofReal_mul_I, one_mul]; exact h
  aligned := by
    rw [inner_smul_right, norm_mul, ph, Complex.norm_exp_ofReal_mul_I, one_mul]
    let z := ⟪u,v⟫
    change Complex.exp (↑(-z.arg) * Complex.I) * z = ↑‖z‖
    calc
      _ = Complex.exp (↑(-z.arg) * Complex.I) *
          (‖z‖ * Complex.exp (z.arg * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf; simp
```

### `PhyslibQuantumOptics.Interface.State.contrast`

Transverse contrast after tracing over the residual mode.

```lean
def PhyslibQuantumOptics.Interface.State.contrast.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) : ℝ
```

Definition:

```lean
def contrast : ℝ := 2 * ‖⟪s.u,s.v⟫‖
```

### `PhyslibQuantumOptics.Interface.State.range`

```lean
theorem PhyslibQuantumOptics.Interface.State.range.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) : s.contrast ∈ Set.Icc 0 1
```

### `PhyslibQuantumOptics.Interface.State.visibility`

```lean
theorem PhyslibQuantumOptics.Interface.State.visibility.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  s.contrast = 2 * ‖s.u‖ * ‖s.v‖ * ‖PhyslibQuantumOptics.overlap s.u s.v‖
```

### `PhyslibQuantumOptics.Interface.State.fidelity`

Projection onto the normalised Bell vector, leaving the residual
degrees of freedom unmeasured.

```lean
def PhyslibQuantumOptics.Interface.State.fidelity.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) : ℝ
```

Definition:

```lean
def fidelity : ℝ := ‖((√2 / 2 : ℝ) : ℂ) • (s.u + s.v)‖^2
```

### `PhyslibQuantumOptics.Interface.State.fidelity_eq`

```lean
theorem PhyslibQuantumOptics.Interface.State.fidelity_eq.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  s.fidelity = (1 + s.contrast) / 2
```

### `PhyslibQuantumOptics.Interface.State.prob`

Sum the two branch amplitudes at the selected output port pair.
The squared norm sums over all unresolved final modes.

```lean
def PhyslibQuantumOptics.Interface.State.prob.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (U V : PhyslibQuantumMechanics.Circuit.Gate) (a b : Bool) : ℝ
```

Definition:

```lean
def prob (U V : Gate) (a b : Bool) : ℝ :=
  ‖(U (index a) 0 * V (index b) 0) • s.u + (U (index a) 1 * V (index b) 1) • s.v‖^2
```

### `PhyslibQuantumOptics.Interface.State.trace`

```lean
theorem PhyslibQuantumOptics.Interface.State.trace.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (U V : PhyslibQuantumMechanics.Circuit.Gate) (a b : Bool) :
  s.prob U V a b =
    ‖s.u‖ ^ 2 * (PhyslibQuantumMechanics.Circuit.row U a).d₀ *
          (PhyslibQuantumMechanics.Circuit.row V b).d₀ +
        ‖s.v‖ ^ 2 * (PhyslibQuantumMechanics.Circuit.row U a).d₁ *
          (PhyslibQuantumMechanics.Circuit.row V b).d₁ +
      s.contrast *
        ((PhyslibQuantumMechanics.Circuit.row U a).cross *
            (PhyslibQuantumMechanics.Circuit.row V b).cross).re
```

### `PhyslibQuantumOptics.Interface.State.probability`

General local analysers with polar angles θ,η and azimuths α,β.
The two singles have a common branching imbalance.

```lean
theorem PhyslibQuantumOptics.Interface.State.probability.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : ℝ) (a b : Bool) :
  s.prob (PhyslibQuantumMechanics.Circuit.analyser θ α)
      (PhyslibQuantumMechanics.Circuit.analyser η β) a b =
    (1 +
          (PhyslibQuantumMechanics.Circuit.sign a * Real.cos θ +
              PhyslibQuantumMechanics.Circuit.sign b * Real.cos η) *
            (‖s.u‖ ^ 2 - ‖s.v‖ ^ 2) +
        PhyslibQuantumMechanics.Circuit.sign a * PhyslibQuantumMechanics.Circuit.sign b *
          (Real.cos θ * Real.cos η + s.contrast * Real.sin θ * Real.sin η * Real.cos (α + β))) /
      4
```
