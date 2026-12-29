# Parity kernels for arbitrary phase-space displacements

Module `PhyslibQuantumOptics.Sources.PhaseKernel`, source [`PhyslibQuantumOptics/Sources/PhaseKernel.lean`](../../../PhyslibQuantumOptics/Sources/PhaseKernel.lean).

The real and imaginary parts give the position and momentum centres in
oscillator units, with no further scale factor. Position correlations
and momentum correlations have opposite signs for the phase-zero pump.

### `PhyslibQuantumOptics.CV.Phase.joint`

Joint parity kernel. Momentum enters with the second sign reversed.

```lean
def PhyslibQuantumOptics.CV.Phase.joint (r : ℝ) (a b : ℂ) : ℝ
```

Definition:

```lean
def joint (r : ℝ) (a b : ℂ) : ℝ :=
  CV.joint r a.re b.re * CV.joint r a.im (-b.im)
```

### `PhyslibQuantumOptics.CV.Phase.marginal`

The reduced thermal state has a rotation-invariant parity kernel.

```lean
def PhyslibQuantumOptics.CV.Phase.marginal (r : ℝ) (a : ℂ) : ℝ
```

Definition:

```lean
def marginal (r : ℝ) (a : ℂ) : ℝ := CV.marginal r ‖a‖
```

### `PhyslibQuantumOptics.CV.Phase.joint_mem`

```lean
theorem PhyslibQuantumOptics.CV.Phase.joint_mem (r : ℝ) (a b : ℂ) :
  PhyslibQuantumOptics.CV.Phase.joint r a b ∈ Set.Ioc 0 1
```
