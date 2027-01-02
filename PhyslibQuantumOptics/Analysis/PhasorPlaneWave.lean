/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Analysis.Phasor
import MaxwellHelmholtz.Examples

/-!
# A nonzero source-free Maxwell phasor

With `ω = μ = ε = 1` and the `exp (−it)` time convention, the fields
`E = (1,0,0) exp (iz)` and `H = (0,1,0) exp (iz)` propagate along the positive
third axis. This example checks the signs of both curl equations and exhibits
fields satisfying the regularity assumptions of the analyticity theorems.
-/

open MaxwellHelmholtz

namespace PhyslibQuantumOptics

/-- A linearly polarised unit plane wave satisfying both curl and both divergence laws. -/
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

/-- The electric field is nonzero at the origin. -/
theorem unitPlaneWave_electric_origin : phasorComponent unitPlaneWave.E 0 0 = 1 := by
  simp [phasorComponent, unitPlaneWave, planeWaveField, planeWaveScalar]

private theorem planeWave_regular (k : MaxwellHelmholtz.Space) (A : MaxwellHelmholtz.Vector)
    (y : MaxwellHelmholtz.Space) : ComponentwiseContDiffAt 2 (planeWaveField k A) y :=
  fun _ => contDiffAt_const.mul (planeWavePhaseCLM k).contDiff.contDiffAt.cexp

/-- Both fields of the unit plane wave meet the Maxwell-to-analyticity hypotheses. -/
theorem unitPlaneWave_analytic (a : Fin 3) :
    AnalyticOnNhd ℝ (phasorComponent unitPlaneWave.E a) Set.univ ∧
    AnalyticOnNhd ℝ (phasorComponent unitPlaneWave.H a) Set.univ := by
  have hE : ∀ y, ComponentwiseContDiffAt 2 unitPlaneWave.E y := planeWave_regular _ _
  have hH : ∀ y, ComponentwiseContDiffAt 2 unitPlaneWave.H y := planeWave_regular _ _
  exact ⟨analyticOnNhd_electricComponent unitPlaneWave isOpen_univ hE
      (fun x _ i => (hH x.ofLp i).differentiableAt (by norm_num)) a,
    analyticOnNhd_magneticComponent unitPlaneWave isOpen_univ hH
      (fun x _ i => (hE x.ofLp i).differentiableAt (by norm_num)) a⟩

end PhyslibQuantumOptics
