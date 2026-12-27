# A uniform bound on long gaps in a photon record

Module `PhyslibQuantumOptics.Sources.DetectorEffect`, source [`PhyslibQuantumOptics/Sources/DetectorEffect.lean`](../../../PhyslibQuantumOptics/Sources/DetectorEffect.lean).

## Overview

An empty gate can be much more likely for an atom that can enter a
dark state. We first bound this probability for a two-level atom. A
weighted trace decays at a known rate even though the instantaneous
emission rate can vanish on the ground state.

In lifetime units take unit drive, detuning within 1/30 of −1/2,
one-half efficiency and background rate 1/100. Use the Hermitian weight
with diagonal 62, 52 and upper off-diagonal −6−9i. The weight lies
between 45 and 69 times the identity. Its adjoint derivative under
the absence of a record is at most −13/100 times the weight.

## Key results

* `weight_bounds` compares the weight with the trace on every positive matrix.
* `weight_decay` proves the pointwise adjoint inequality on the full interval.
* `weighted_gate` allows any differentiable evolution obeying this inequality.
* `gate_bound` gives a bound uniform in the initial density matrix.

## Hypotheses

The transition has exactly one decay channel. Frequencies are angular
and the signed detuning is laser minus atom. The gate has a fixed
efficiency and independent Poisson background with no dead time.

### `PhyslibQuantumOptics.Detector.probe`

The expectation of a Hermitian matrix with entries a, b on the
diagonal and x + iy in the upper off-diagonal position.

```lean
def PhyslibQuantumOptics.Detector.probe (a b x y : ℝ) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) :
  ℝ
```

Definition:

```lean
def probe (a b x y : ℝ) (ρ : Mat) : ℝ :=
  a * (ρ 0 0).re + b * (ρ 1 1).re + 2 * (x * (ρ 0 1).re + y * (ρ 0 1).im)
```

### `PhyslibQuantumOptics.Detector.probe_nonneg`

A two-by-two test for positivity of a real-valued linear observable.

```lean
theorem PhyslibQuantumOptics.Detector.probe_nonneg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hd : x ^ 2 + y ^ 2 ≤ a * b) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (hρ : Matrix.PosSemidef ρ) : 0 ≤ PhyslibQuantumOptics.Detector.probe a b x y ρ
```

Hypotheses:

- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hd : x ^ 2 + y ^ 2 ≤ a * b`
- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Detector.weight`

Weighted probability of a conditional state.

```lean
def PhyslibQuantumOptics.Detector.weight (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat) : ℝ
```

Definition:

```lean
def weight (ρ : Mat) : ℝ := probe 62 52 (-6) (-9) ρ
```

### `PhyslibQuantumOptics.Detector.weightMap`

The weight is linear even for unnormalised states.

```lean
def PhyslibQuantumOptics.Detector.weightMap : PhyslibQuantumMechanics.AtomicPhysics.Mat →L[ℝ] ℝ
```

Definition:

```lean
def weightMap : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := weight
    map_add' := by
      intro A B
      simp only [weight, probe, Matrix.add_apply, Complex.add_re, Complex.add_im]
      ring
    map_smul' := by
      intro c A
      simp [weight, probe, Complex.real_smul]
      ring }
```

### `PhyslibQuantumOptics.Detector.weight_bounds`

Comparison of the linear weight with ordinary probability.

```lean
theorem PhyslibQuantumOptics.Detector.weight_bounds {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (hρ : Matrix.PosSemidef ρ) :
  45 * PhyslibQuantumOptics.Detector.mass ρ ≤ PhyslibQuantumOptics.Detector.weight ρ ∧
    PhyslibQuantumOptics.Detector.weight ρ ≤ 69 * PhyslibQuantumOptics.Detector.mass ρ
```

Hypotheses:

- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Detector.gateGenerator`

The conditional generator at unit drive and linewidth with a
half-efficient counter and one background event per hundred lifetimes.

```lean
def PhyslibQuantumOptics.Detector.gateGenerator (d : ℝ) :
  Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def gateGenerator (d : ℝ) := silent (drive d 1) (decay 1) () (1/2) (1/100)
```

### `PhyslibQuantumOptics.Detector.residual_eq`

The residual of the adjoint differential inequality is an explicit
Hermitian observable affine in the detuning.

```lean
theorem PhyslibQuantumOptics.Detector.residual_eq (d : ℝ) {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (hρ : Matrix.IsHermitian ρ) :
  -PhyslibQuantumOptics.Detector.weight ((PhyslibQuantumOptics.Detector.gateGenerator d) ρ) -
      13 / 100 * PhyslibQuantumOptics.Detector.weight ρ =
    PhyslibQuantumOptics.Detector.probe (39 / 25) (144 / 25) (-9 * d - 57 / 25) (6 * d + 79 / 50) ρ
```

Hypotheses:

- `hρ : Matrix.IsHermitian ρ`

### `PhyslibQuantumOptics.Detector.weight_decay`

One weight works for the whole detuning band.

```lean
theorem PhyslibQuantumOptics.Detector.weight_decay {d : ℝ} (hd : |d + 1 / 2| ≤ 1 / 30)
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hρ : Matrix.PosSemidef ρ) :
  PhyslibQuantumOptics.Detector.weight ((PhyslibQuantumOptics.Detector.gateGenerator d) ρ) +
      13 / 100 * PhyslibQuantumOptics.Detector.weight ρ ≤
    0
```

Hypotheses:

- `hd : |d + 1 / 2| ≤ 1 / 30`
- `hρ : Matrix.PosSemidef ρ`

### `PhyslibQuantumOptics.Detector.weighted_gate`

An integrated bound for a differentiable positive evolution. This
form also permits loss of probability at an absorbing boundary.

```lean
theorem PhyslibQuantumOptics.Detector.weighted_gate {ρ : ℝ → PhyslibQuantumMechanics.AtomicPhysics.Mat}
  {T : ℝ} (hT : 0 ≤ T) (hρ : ∀ t ∈ Set.Icc 0 T, Matrix.PosSemidef (ρ t))
  (hc : ContinuousOn (fun t => PhyslibQuantumOptics.Detector.weight (ρ t)) (Set.Icc 0 T))
  (hd :
    ∀ t ∈ Set.Ioo 0 T,
      ∃ v,
        HasDerivAt (fun s => PhyslibQuantumOptics.Detector.weight (ρ s)) v t ∧
          v + 13 / 100 * PhyslibQuantumOptics.Detector.weight (ρ t) ≤ 0) :
  PhyslibQuantumOptics.Detector.mass (ρ T) ≤
    23 / 15 * Real.exp (-(13 / 100) * T) * PhyslibQuantumOptics.Detector.mass (ρ 0)
```

Hypotheses:

- `hT : 0 ≤ T`
- `hρ : ∀ t ∈ Set.Icc 0 T, Matrix.PosSemidef (ρ t)`
- `hc : ContinuousOn (fun t => PhyslibQuantumOptics.Detector.weight (ρ t)) (Set.Icc 0 T)`
- `hd : ∀ t ∈ Set.Ioo 0 T, ∃ v, HasDerivAt (fun s => PhyslibQuantumOptics.Detector.weight (ρ s)) v t ∧ v + 13 / 100 * PhyslibQuantumOptics.Detector.weight (ρ t) ≤ 0`

### `PhyslibQuantumOptics.Detector.gate_bound`

The uniform no-record bound holds for a positive input of any
mass. It can therefore be applied again after an unobserved interval.

```lean
theorem PhyslibQuantumOptics.Detector.gate_bound {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat}
  (hρ : Matrix.PosSemidef ρ) {d T : ℝ} (hd : |d + 1 / 2| ≤ 1 / 30) (hT : 0 ≤ T) :
  PhyslibQuantumOptics.Detector.mass
      ((PhyslibQuantumOptics.Detector.noClick (PhyslibQuantumMechanics.AtomicPhysics.drive d 1)
          (PhyslibQuantumMechanics.AtomicPhysics.decay 1) () (1 / 2) (1 / 100) T)
        ρ) ≤
    23 / 15 * Real.exp (-(13 / 100) * T) * PhyslibQuantumOptics.Detector.mass ρ
```

Hypotheses:

- `hρ : Matrix.PosSemidef ρ`
- `hd : |d + 1 / 2| ≤ 1 / 30`
- `hT : 0 ≤ T`
