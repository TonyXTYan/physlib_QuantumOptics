# Exact sign probabilities for a correlated pair

Module `PhyslibQuantumOptics.Sources.HomodyneRanks`, source [`PhyslibQuantumOptics/Sources/HomodyneRanks.lean`](../../../PhyslibQuantumOptics/Sources/HomodyneRanks.lean).

At analogue correlation 1/2, cyclically changing the reference point
among 0, x and y preserves the law of the differences. The three cyclic
choices and their negatives exhaust the six strict rankings. In two of
the six pairs both differences are positive, in two both are negative,
and each opposite-sign pattern occurs once. Ties have zero probability.

This argument uses only Gaussian characteristic functions and symmetry.
It avoids assuming a formula for the sign correlation.

### `PhyslibQuantumOptics.Homodyne.first_gaussian`

The first coordinate has the expected Gaussian law at any phases.

```lean
theorem PhyslibQuantumOptics.Homodyne.first_gaussian (r θ φ : ℝ) :
  MeasureTheory.Measure.map Prod.fst (PhyslibQuantumOptics.Homodyne.law r θ φ) =
    ProbabilityTheory.gaussianReal 0 (PhyslibQuantumOptics.Homodyne.variance r)
```

### `PhyslibQuantumOptics.Homodyne.first_nonzero`

A sign threshold has no atom at the tie.

```lean
theorem PhyslibQuantumOptics.Homodyne.first_nonzero (r θ φ : ℝ) :
  ∀ᵐ (z : ℝ × ℝ) ∂PhyslibQuantumOptics.Homodyne.law r θ φ, z.1 ≠ 0
```

### `PhyslibQuantumOptics.Homodyne.cycle`

Changing the reference from u to v takes (u−v,u−w) to (v−w,v−u).

```lean
def PhyslibQuantumOptics.Homodyne.cycle (z : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def cycle (z : ℝ × ℝ) : ℝ × ℝ := (z.2 - z.1, -z.1)
```

### `PhyslibQuantumOptics.Homodyne.sign_reversal`

Simultaneous reversal of the two signs preserves the analogue law.

```lean
theorem PhyslibQuantumOptics.Homodyne.sign_reversal (r θ φ : ℝ) :
  MeasureTheory.MeasurePreserving (fun z => -z) (PhyslibQuantumOptics.Homodyne.law r θ φ)
    (PhyslibQuantumOptics.Homodyne.law r θ φ)
```

### `PhyslibQuantumOptics.Homodyne.cyclic`

Cyclic invariance is specific to correlation 1/2.

```lean
theorem PhyslibQuantumOptics.Homodyne.cyclic {r θ φ : ℝ}
  (h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = PhyslibQuantumOptics.CV.A r) :
  MeasureTheory.MeasurePreserving PhyslibQuantumOptics.Homodyne.cycle
    (PhyslibQuantumOptics.Homodyne.law r θ φ) (PhyslibQuantumOptics.Homodyne.law r θ φ)
```

Hypotheses:

- `h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = PhyslibQuantumOptics.CV.A r`

### `PhyslibQuantumOptics.Homodyne.ranked`

Exactly two of the six ranks produce each same-sign pair and one
produces each specified opposite-sign pair.

```lean
theorem PhyslibQuantumOptics.Homodyne.ranked {r θ φ : ℝ}
  (h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = PhyslibQuantumOptics.CV.A r)
  (x y a b : Bool) :
  ∫ (z : ℝ × ℝ),
      PhyslibQuantumOptics.Homodyne.signBin.mass x a z.1 *
        PhyslibQuantumOptics.Homodyne.signBin.mass y b
          z.2 ∂PhyslibQuantumOptics.Homodyne.law r θ φ =
    (if a = b then 2 else 1) / 6
```

Hypotheses:

- `h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = PhyslibQuantumOptics.CV.A r`

### `PhyslibQuantumOptics.Homodyne.ranked_neg`

Reversing the sign of the correlation interchanges one arm’s two
bins almost surely.

```lean
theorem PhyslibQuantumOptics.Homodyne.ranked_neg {r θ φ : ℝ}
  (h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = -PhyslibQuantumOptics.CV.A r)
  (x y a b : Bool) :
  ∫ (z : ℝ × ℝ),
      PhyslibQuantumOptics.Homodyne.signBin.mass x a z.1 *
        PhyslibQuantumOptics.Homodyne.signBin.mass y b
          z.2 ∂PhyslibQuantumOptics.Homodyne.law r θ φ =
    (if a = b then 1 else 2) / 6
```

Hypotheses:

- `h : 2 * PhyslibQuantumOptics.CV.B r * Real.cos (θ + φ) = -PhyslibQuantumOptics.CV.A r`
