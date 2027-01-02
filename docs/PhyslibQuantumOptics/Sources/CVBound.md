# The sharp scalar inequality for Gaussian parity correlations

Module `PhyslibQuantumOptics.Sources.CVBound`, source [`PhyslibQuantumOptics/Sources/CVBound.lean`](../../../PhyslibQuantumOptics/Sources/CVBound.lean).

The correlation is a Gaussian of a distance. If three distances are
x, y and z, the fourth is at most their sum. We maximise the resulting
three-variable bound on a compact box. At any nonzero interior maximum
the three positive distances must agree. Otherwise Rolle's theorem
would give two positive stationary points of t exp(−t²).

### `PhyslibQuantumOptics.CV.ceiling`

Supremum over squeezing and real displaced-parity settings.

```lean
def PhyslibQuantumOptics.CV.ceiling : ℝ
```

Definition:

```lean
def ceiling : ℝ := 8/3 * exp (-(log 3)/8)
```

### `PhyslibQuantumOptics.CV.ceiling_gt`

```lean
theorem PhyslibQuantumOptics.CV.ceiling_gt : 11 / 5 < PhyslibQuantumOptics.CV.ceiling
```

### `PhyslibQuantumOptics.CV.gaussian_bound`

For any triple, including limits where some distance vanishes, the
Gaussian CHSH expression is bounded by (8/3) times 3 to the power −1/8.

```lean
theorem PhyslibQuantumOptics.CV.gaussian_bound (x y z : ℝ) :
  Real.exp (-x ^ 2) + Real.exp (-y ^ 2) + Real.exp (-z ^ 2) - Real.exp (-(x + y + z) ^ 2) ≤
    PhyslibQuantumOptics.CV.ceiling
```
