# A nonzero source-free Maxwell phasor

Module `PhyslibQuantumOptics.Analysis.PhasorPlaneWave`, source [`PhyslibQuantumOptics/Analysis/PhasorPlaneWave.lean`](../../../PhyslibQuantumOptics/Analysis/PhasorPlaneWave.lean).

With `ω = μ = ε = 1` and the `exp (−it)` time convention, the fields
`E = (1,0,0) exp (iz)` and `H = (0,1,0) exp (iz)` propagate along the positive
third axis. This example checks the signs of both curl equations and exhibits
fields satisfying the regularity assumptions of the analyticity theorems.

### `PhyslibQuantumOptics.unitPlaneWave`

A linearly polarised unit plane wave satisfying both curl and both divergence laws.

```lean
def PhyslibQuantumOptics.unitPlaneWave : MaxwellHelmholtz.FreeSpaceMaxwellSystem
```

Definition:

```lean
noncomputable def unitPlaneWave : FreeSpaceMaxwellSystem where
  ω := 1
  ε := 1
  μ := 1
  epsilon_pos := zero_lt_one
  mu_pos := zero_lt_one
  E := planeWaveField ![0, 0, 1] ![1, 0, 0]
  D := planeWaveField ![0, 0, 1] ![1, 0, 0]
  H := planeWaveField ![0, 0, 1] ![0, 1, 0]
  B := planeWaveField ![0, 0, 1] ![0, 1, 0]
  faraday := by
    intro x
    funext a
    unfold curl
    simp only [partialDeriv_planeWaveField_component]
    fin_cases a <;> simp [planeWaveField]
  ampere := by
    intro x
    funext a
    unfold curl
    simp only [partialDeriv_planeWaveField_component]
    fin_cases a <;> simp [planeWaveField]
  gaussD := divergence_planeWaveField_eq_zero _ _ (by
    simp [waveVectorDotAmplitude, Fin.sum_univ_three])
  gaussB := divergence_planeWaveField_eq_zero _ _ (by
    simp [waveVectorDotAmplitude, Fin.sum_univ_three])
  constitutiveD := by simp
  constitutiveB := by simp
```

### `PhyslibQuantumOptics.unitPlaneWave_electric_origin`

The electric field is nonzero at the origin.

```lean
theorem PhyslibQuantumOptics.unitPlaneWave_electric_origin :
  PhyslibQuantumOptics.phasorComponent PhyslibQuantumOptics.unitPlaneWave.E 0 0 = 1
```

### `PhyslibQuantumOptics.unitPlaneWave_analytic`

Both fields of the unit plane wave meet the Maxwell-to-analyticity hypotheses.

```lean
theorem PhyslibQuantumOptics.unitPlaneWave_analytic (a : Fin 3) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.phasorComponent PhyslibQuantumOptics.unitPlaneWave.E a)
      Set.univ ∧
    AnalyticOnNhd ℝ (PhyslibQuantumOptics.phasorComponent PhyslibQuantumOptics.unitPlaneWave.H a)
      Set.univ
```
