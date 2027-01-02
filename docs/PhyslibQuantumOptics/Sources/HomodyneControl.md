# Independent quadrature controls and unequal efficiencies

Module `PhyslibQuantumOptics.Sources.HomodyneControl`, source [`PhyslibQuantumOptics/Sources/HomodyneControl.lean`](../../../PhyslibQuantumOptics/Sources/HomodyneControl.lean).

When the phases sum to a right angle modulo π, the two analogue
readings are independent for every squeezing. Sign binning then gives a
uniform table. If each arm independently loses a reading and reports
−1 on loss, the four probabilities can still be computed exactly.

### `PhyslibQuantumOptics.Homodyne.variance`

Single-mode output variance.

```lean
def PhyslibQuantumOptics.Homodyne.variance (r : ℝ) : NNReal
```

Definition:

```lean
def variance (r : ℝ) : ℝ≥0 := ⟨A r / 2, div_nonneg (A_pos r).le (by norm_num)⟩
```

### `PhyslibQuantumOptics.Homodyne.variance_pos`

```lean
theorem PhyslibQuantumOptics.Homodyne.variance_pos (r : ℝ) : 0 < PhyslibQuantumOptics.Homodyne.variance r
```

### `PhyslibQuantumOptics.Homodyne.independent`

At zero cross covariance the full law is the product of two Gaussians.

```lean
theorem PhyslibQuantumOptics.Homodyne.independent {r θ φ : ℝ}
  (h : PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = 0) :
  PhyslibQuantumOptics.Homodyne.law r θ φ =
    (ProbabilityTheory.gaussianReal 0 (PhyslibQuantumOptics.Homodyne.variance r)).prod
      (ProbabilityTheory.gaussianReal 0 (PhyslibQuantumOptics.Homodyne.variance r))
```

Hypotheses:

- `h : PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = 0`

### `PhyslibQuantumOptics.Homodyne.sign_balanced`

A centred Gaussian with positive variance assigns equal probability
to the sign bins. The tie rule affects a set of measure zero.

```lean
theorem PhyslibQuantumOptics.Homodyne.sign_balanced {v : NNReal} (hv : 0 < v) (x a : Bool) :
  ∫ (z : ℝ), PhyslibQuantumOptics.Homodyne.signBin.mass x a z ∂ProbabilityTheory.gaussianReal 0 v =
    1 / 2
```

Hypotheses:

- `hv : 0 < v`

### `PhyslibQuantumOptics.Homodyne.orthogonal_cell`

At orthogonal phases, each setting-conditioned cell is exactly 1/4.

```lean
theorem PhyslibQuantumOptics.Homodyne.orthogonal_cell (r : ℝ) (θ φ : Bool → ℝ) (x y : Bool)
  (h : PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0) (a b : Bool) :
  PhyslibQuantumOptics.Homodyne.table r θ φ PhyslibQuantumOptics.Homodyne.signBin
      PhyslibQuantumOptics.Homodyne.signBin x y a b =
    1 / 4
```

Hypotheses:

- `h : PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0`

### `PhyslibQuantumOptics.Homodyne.lostSign`

Sign probabilities when a failed detector reports −1.

```lean
def PhyslibQuantumOptics.Homodyne.lostSign (e : ℝ) (a : Bool) : ℝ
```

Definition:

```lean
def lostSign (e : ℝ) (a : Bool) : ℝ := if a then 1 - e/2 else e/2
```

### `PhyslibQuantumOptics.Homodyne.loss_cell`

Unequal efficiencies may also depend on the local setting.

```lean
theorem PhyslibQuantumOptics.Homodyne.loss_cell (r : ℝ) (θ φ : Bool → ℝ) (η κ : Bool → ↑(Set.Icc 0 1))
  (x y : Bool) (h : PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0) (a b : Bool) :
  PhyslibQuantumOptics.Homodyne.table r θ φ
      (PhyslibQuantumOptics.Homodyne.inefficient η PhyslibQuantumOptics.Homodyne.signBin)
      (PhyslibQuantumOptics.Homodyne.inefficient κ PhyslibQuantumOptics.Homodyne.signBin) x y a b =
    PhyslibQuantumOptics.Homodyne.lostSign (↑(η x)) a *
      PhyslibQuantumOptics.Homodyne.lostSign (↑(κ y)) b
```

Hypotheses:

- `h : PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0`

### `PhyslibQuantumOptics.Homodyne.loss_score`

For setting-independent efficiencies and orthogonal phase sums,
only the product of the two loss biases contributes to the score.

```lean
theorem PhyslibQuantumOptics.Homodyne.loss_score (r : ℝ) (θ φ : Bool → ℝ) (η κ : ↑(Set.Icc 0 1))
  (h : ∀ (x y : Bool), PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.Homodyne.table r θ φ
        (PhyslibQuantumOptics.Homodyne.inefficient (fun x => η)
          PhyslibQuantumOptics.Homodyne.signBin)
        (PhyslibQuantumOptics.Homodyne.inefficient (fun x => κ)
          PhyslibQuantumOptics.Homodyne.signBin))
      x y =
    2 * (1 - ↑η) * (1 - ↑κ)
```

Hypotheses:

- `h : ∀ (x y : Bool), PhyslibQuantumOptics.CV.B r * Real.cos (θ x + φ y) = 0`

### `PhyslibQuantumOptics.Homodyne.orthogonal_example`

One position and one momentum measurement, 90% and 80% efficient.
The score 1/25 is a loss bias even at nonzero squeezing.

```lean
theorem PhyslibQuantumOptics.Homodyne.orthogonal_example (r : ℝ) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.Homodyne.table r (fun x => 0) (fun x => Real.pi / 2)
        (PhyslibQuantumOptics.Homodyne.inefficient (fun x => ⟨0.90, ⋯⟩)
          PhyslibQuantumOptics.Homodyne.signBin)
        (PhyslibQuantumOptics.Homodyne.inefficient (fun x => ⟨0.80, ⋯⟩)
          PhyslibQuantumOptics.Homodyne.signBin))
      false false =
    1 / 25
```
