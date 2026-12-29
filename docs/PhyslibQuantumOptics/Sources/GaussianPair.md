# Gaussian overlaps of a two-mode squeezed vacuum

Module `PhyslibQuantumOptics.Sources.GaussianPair`, source [`PhyslibQuantumOptics/Sources/GaussianPair.lean`](../../../PhyslibQuantumOptics/Sources/GaussianPair.lean).

The hyperbolic transformation of the two position coordinates pulls
the vacuum back to the real squeezed amplitude. Reflection about a
displaced centre implements displaced number parity. Completing the
square gives the overlaps for reflection on either arm or on both
arms, including the normalisation and integrability of the position
density. The displacement parameters are real and in oscillator units.

### `PhyslibQuantumOptics.CV.squeeze_pullback`

Pull the two-mode vacuum back by the inverse squeeze of determinant one.

```lean
theorem PhyslibQuantumOptics.CV.squeeze_pullback (r x y : ℝ) :
  PhyslibQuantumOptics.CV.psi r x y =
    PhyslibQuantumOptics.CV.psi 0 (Real.cosh r * x - Real.sinh r * y)
      (Real.cosh r * y - Real.sinh r * x)
```

### `PhyslibQuantumOptics.CV.complete_square`

Complete a square in the second coordinate. The remaining precision
in the first coordinate is the reciprocal of A.

```lean
theorem PhyslibQuantumOptics.CV.complete_square (r x y : ℝ) :
  PhyslibQuantumOptics.CV.quad r x y =
    x ^ 2 / PhyslibQuantumOptics.CV.A r +
      PhyslibQuantumOptics.CV.A r *
        (y - PhyslibQuantumOptics.CV.B r / PhyslibQuantumOptics.CV.A r * x) ^ 2
```

### `PhyslibQuantumOptics.CV.normal_integrable`

```lean
theorem PhyslibQuantumOptics.CV.normal_integrable (r : ℝ) :
  (∀ (x : ℝ),
      MeasureTheory.Integrable
        (fun y => PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x y)
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable
      (fun x => ∫ (y : ℝ), PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x y)
      MeasureTheory.volume
```

### `PhyslibQuantumOptics.CV.normal`

The position density integrates to one for every finite squeeze.

```lean
theorem PhyslibQuantumOptics.CV.normal (r : ℝ) :
  ∫ (x : ℝ) (y : ℝ), PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x y = 1
```

### `PhyslibQuantumOptics.CV.joint_integrable`

```lean
theorem PhyslibQuantumOptics.CV.joint_integrable (r a b : ℝ) :
  (∀ (x : ℝ),
      MeasureTheory.Integrable
        (fun y =>
          PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) (2 * b - y))
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable
      (fun x =>
        ∫ (y : ℝ),
          PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) (2 * b - y))
      MeasureTheory.volume
```

### `PhyslibQuantumOptics.CV.joint_overlap`

Reflecting both arms gives the joint parity expectation.

```lean
theorem PhyslibQuantumOptics.CV.joint_overlap (r a b : ℝ) :
  ∫ (x : ℝ) (y : ℝ),
      PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) (2 * b - y) =
    PhyslibQuantumOptics.CV.joint r a b
```

### `PhyslibQuantumOptics.CV.left_integrable`

```lean
theorem PhyslibQuantumOptics.CV.left_integrable (r a : ℝ) :
  (∀ (x : ℝ),
      MeasureTheory.Integrable
        (fun y => PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) y)
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable
      (fun x =>
        ∫ (y : ℝ), PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) y)
      MeasureTheory.volume
```

### `PhyslibQuantumOptics.CV.left_overlap`

Reflect only the first arm, integrating over all positions on the second.

```lean
theorem PhyslibQuantumOptics.CV.left_overlap (r a : ℝ) :
  ∫ (x : ℝ) (y : ℝ),
      PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r (2 * a - x) y =
    PhyslibQuantumOptics.CV.marginal r a
```

### `PhyslibQuantumOptics.CV.right_integrable`

```lean
theorem PhyslibQuantumOptics.CV.right_integrable (r b : ℝ) :
  (∀ (x : ℝ),
      MeasureTheory.Integrable
        (fun y => PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x (2 * b - y))
        MeasureTheory.volume) ∧
    MeasureTheory.Integrable
      (fun x =>
        ∫ (y : ℝ), PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x (2 * b - y))
      MeasureTheory.volume
```

### `PhyslibQuantumOptics.CV.right_overlap`

Reflect only the second arm, integrating over all positions on the first.

```lean
theorem PhyslibQuantumOptics.CV.right_overlap (r b : ℝ) :
  ∫ (x : ℝ) (y : ℝ),
      PhyslibQuantumOptics.CV.psi r x y * PhyslibQuantumOptics.CV.psi r x (2 * b - y) =
    PhyslibQuantumOptics.CV.marginal r b
```
