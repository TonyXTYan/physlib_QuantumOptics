# The Gaussian bound for arbitrary phase-space centres

Module `PhyslibQuantumOptics.Sources.PhaseGeometry`, source [`PhyslibQuantumOptics/Sources/PhaseGeometry.lean`](../../../PhyslibQuantumOptics/Sources/PhaseGeometry.lean).

Group the four real coordinates into two lengths, for position and
momentum. In each plane either the fourth length is strictly below the
sum of the others or that plane contributes a product kernel on the
four settings. A strict inequality in either plane suffices. If both
are products the correlation matrix has rank at most one.

### `PhyslibQuantumOptics.CV.Phase.kernel_bound`

The full phase-space family has the same strict upper bound.
The rank-one case already obeys the classical bound.

```lean
theorem PhyslibQuantumOptics.CV.Phase.kernel_bound (r : ℝ) (a b c d : ℂ) :
  PhyslibQuantumOptics.CV.Phase.joint r a b + PhyslibQuantumOptics.CV.Phase.joint r a d +
        PhyslibQuantumOptics.CV.Phase.joint r c b -
      PhyslibQuantumOptics.CV.Phase.joint r c d <
    PhyslibQuantumOptics.CV.ceiling
```
