# From the pair creation Hamiltonian to the position wavefunction

Module `PhyslibQuantumOptics.Sources.CVMehler`, source [`PhyslibQuantumOptics/Sources/CVMehler.lean`](../../../PhyslibQuantumOptics/Sources/CVMehler.lean).

The phase-zero solution in the number basis has only equal occupation
numbers. At oscillator length one its Hermite series sums pointwise to
the real Gaussian used by the continuous-variable measurements. The
factor 1/cosh r cancels the prefactor of the Mehler sum.

### `PhyslibQuantumOptics.CV.mehler_eq`

The summation kernel with the physical vacuum coefficient.

```lean
theorem PhyslibQuantumOptics.CV.mehler_eq (r x y : ℝ) :
  (Real.cosh r)⁻¹ * PhyslibQuantumMechanics.Oscillator.mehler 1 (Real.tanh r) x y =
    PhyslibQuantumOptics.CV.psi r x y
```

### `PhyslibQuantumOptics.CV.position_series`

Position amplitude from the actual diagonal coefficients of the
two-mode squeezed vacuum at pump phase zero.

```lean
theorem PhyslibQuantumOptics.CV.position_series (r x y : ℝ) :
  HasSum
    (fun n =>
      ↑(PhyslibQuantumOptics.tmsv r 1 ⋯) (n, n) *
        ↑(PhyslibQuantumMechanics.Oscillator.hermiteWave 1 n x *
            PhyslibQuantumMechanics.Oscillator.hermiteWave 1 n y))
    ↑(PhyslibQuantumOptics.CV.psi r x y)
```
