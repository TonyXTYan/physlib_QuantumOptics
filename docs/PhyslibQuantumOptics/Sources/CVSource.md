# Continuous variables of a squeezed pair

Module `PhyslibQuantumOptics.Sources.CVSource`, source [`PhyslibQuantumOptics/Sources/CVSource.lean`](../../../PhyslibQuantumOptics/Sources/CVSource.lean).

Use oscillator length one and vacuum quadrature variance 1/2. The pump
phase is zero. The coordinates x and y refer to the two stations. A
displacement a denotes the centre of a reflection x ↦ 2a − x, in these
same position units. The Gaussian kernels below will be obtained as
overlaps of the normalised wavefunction with its reflections.

### `PhyslibQuantumOptics.CV.A`

Twice the variance of either individual quadrature.

```lean
def PhyslibQuantumOptics.CV.A (r : ℝ) : ℝ
```

Definition:

```lean
def A (r : ℝ) := Real.cosh (2*r)
```

### `PhyslibQuantumOptics.CV.B`

Twice the covariance of the position quadratures.

```lean
def PhyslibQuantumOptics.CV.B (r : ℝ) : ℝ
```

Definition:

```lean
def B (r : ℝ) := Real.sinh (2*r)
```

### `PhyslibQuantumOptics.CV.det`

```lean
theorem PhyslibQuantumOptics.CV.det (r : ℝ) :
  PhyslibQuantumOptics.CV.A r ^ 2 - PhyslibQuantumOptics.CV.B r ^ 2 = 1
```

### `PhyslibQuantumOptics.CV.A_pos`

```lean
theorem PhyslibQuantumOptics.CV.A_pos (r : ℝ) : 0 < PhyslibQuantumOptics.CV.A r
```

### `PhyslibQuantumOptics.CV.one_le_A`

```lean
theorem PhyslibQuantumOptics.CV.one_le_A (r : ℝ) : 1 ≤ PhyslibQuantumOptics.CV.A r
```

### `PhyslibQuantumOptics.CV.quad`

Position quadratic form of the real two-mode squeezed state.

```lean
def PhyslibQuantumOptics.CV.quad (r x y : ℝ) : ℝ
```

Definition:

```lean
def quad (r x y : ℝ) := A r * (x^2 + y^2) - 2 * B r * x * y
```

### `PhyslibQuantumOptics.CV.psi`

Position amplitude of the phase-zero source.

```lean
def PhyslibQuantumOptics.CV.psi (r x y : ℝ) : ℝ
```

Definition:

```lean
def psi (r x y : ℝ) :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-quad r x y / 2)
```

### `PhyslibQuantumOptics.CV.joint`

Correlation kernel for two displaced reflections.

```lean
def PhyslibQuantumOptics.CV.joint (r a b : ℝ) : ℝ
```

Definition:

```lean
def joint (r a b : ℝ) := Real.exp (-quad r a b)
```

### `PhyslibQuantumOptics.CV.marginal`

Single-arm parity kernel.

```lean
def PhyslibQuantumOptics.CV.marginal (r a : ℝ) : ℝ
```

Definition:

```lean
def marginal (r a : ℝ) := (A r)⁻¹ * Real.exp (-a^2 / A r)
```

### `PhyslibQuantumOptics.CV.diagonal`

The two normal coordinates squeeze in opposite directions.

```lean
theorem PhyslibQuantumOptics.CV.diagonal (r x y : ℝ) :
  PhyslibQuantumOptics.CV.quad r x y =
    (Real.exp (2 * r) * (x - y) ^ 2 + Real.exp (-(2 * r)) * (x + y) ^ 2) / 2
```

### `PhyslibQuantumOptics.CV.quad_nonneg`

```lean
theorem PhyslibQuantumOptics.CV.quad_nonneg (r x y : ℝ) : 0 ≤ PhyslibQuantumOptics.CV.quad r x y
```

### `PhyslibQuantumOptics.CV.joint_mem`

```lean
theorem PhyslibQuantumOptics.CV.joint_mem (r a b : ℝ) : PhyslibQuantumOptics.CV.joint r a b ∈ Set.Ioc 0 1
```
