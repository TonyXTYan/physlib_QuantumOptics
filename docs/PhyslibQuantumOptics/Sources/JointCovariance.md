# Covariance from two marked photons

Module `PhyslibQuantumOptics.Sources.JointCovariance`, source [`PhyslibQuantumOptics/Sources/JointCovariance.lean`](../../../PhyslibQuantumOptics/Sources/JointCovariance.lean).

## Overview

To compute a joint moment, mark one count in each of two windows.
The later measurement uses the earlier marked state propagated through
the gap. For its mean alone, use the unmarked state. Subtracting the
product of the means leaves precisely the memory of the first count.

## Key results

* `joint_product` computes the product moment as the trace after both
  marked evolutions.
* `joint_covariance` proves the corresponding centred sum over all pairs.
* `covariance_of_reset` shows that erasing the intermediate state
  independently of the count makes this covariance vanish.

## Hypotheses

Use positive count maps with summable marked evolutions. For bounded
jump models these are given by `hasSum_marked`. The gap is any
positive trace-preserving evolution. No stationarity, perfect detection
or independence of the records is required.

### `PhyslibQuantumOptics.Counting.Window.marked_mean`

Summing the count times its probability gives the trace of
the output with one count marked.

```lean
theorem PhyslibQuantumOptics.Counting.Window.marked_mean.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {A : PhyslibQuantumOptics.Counting.Window ι} {X : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ}
  (hX : HasSum (fun n => n • A.out n) X) (ρ : Matrix ι ι ℂ) :
  HasSum (fun n => A.prob ρ n * ↑n) (X ρ).trace.re
```

Hypotheses:

- `hX : HasSum (fun n => n • A.out n) X`

### `PhyslibQuantumOptics.Counting.joint_product`

A product moment uses a marked evolution in each window. This also
proves absolute convergence of the double sum.

```lean
theorem PhyslibQuantumOptics.Counting.joint_product.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {A B : PhyslibQuantumOptics.Counting.Window ι} {X Y : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ}
  (hX : HasSum (fun n => n • A.out n) X) (hY : HasSum (fun n => n • B.out n) Y)
  (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
  (hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef) (hρ : ρ.PosSemidef) :
  HasSum (fun p => PhyslibQuantumOptics.Counting.joint A B gap ρ p.1 p.2 * ↑p.2 * ↑p.1)
    (Y (gap (X ρ))).trace.re
```

Hypotheses:

- `hX : HasSum (fun n => n • A.out n) X`
- `hY : HasSum (fun n => n • B.out n) Y`
- `hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef`
- `hρ : ρ.PosSemidef`

### `PhyslibQuantumOptics.Counting.covariance`

Covariance of two counts. The gap transports the marked state for the
cross moment and the unconditional state for the later mean.

```lean
def PhyslibQuantumOptics.Counting.covariance.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : PhyslibQuantumOptics.Counting.Window ι) (X Y gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ : Matrix ι ι ℂ) : ℝ
```

Definition:

```lean
def covariance (A : Window ι) (X Y gap : Op) (ρ : M) : ℝ :=
  (Y (gap (X ρ))).trace.re - (X ρ).trace.re * (Y (gap (A.total ρ))).trace.re
```

### `PhyslibQuantumOptics.Counting.joint_covariance`

The trace difference equals the centred product summed against
the actual joint law on all pairs of natural numbers.

```lean
theorem PhyslibQuantumOptics.Counting.joint_covariance.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {A B : PhyslibQuantumOptics.Counting.Window ι} {X Y : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ}
  (hX : HasSum (fun n => n • A.out n) X) (hY : HasSum (fun n => n • B.out n) Y)
  (gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
  (hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef)
  (htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace) (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
  HasSum
    (fun p =>
      PhyslibQuantumOptics.Counting.joint A B gap ρ p.1 p.2 * (↑p.1 - (X ρ).trace.re) *
        (↑p.2 - (Y (gap (A.total ρ))).trace.re))
    (PhyslibQuantumOptics.Counting.covariance A X Y gap ρ)
```

Hypotheses:

- `hX : HasSum (fun n => n • A.out n) X`
- `hY : HasSum (fun n => n • B.out n) Y`
- `hgap : ∀ {σ : Matrix ι ι ℂ}, σ.PosSemidef → (gap σ).PosSemidef`
- `htr : ∀ (σ : Matrix ι ι ℂ), (gap σ).trace = σ.trace`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`

### `PhyslibQuantumOptics.Counting.covariance_of_reset`

A gap that resets its input to a fixed density matrix times the
input weight erases the covariance, whatever the second counting law.

```lean
theorem PhyslibQuantumOptics.Counting.covariance_of_reset.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A : PhyslibQuantumOptics.Counting.Window ι) (X Y gap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
  (ρ σ : Matrix ι ι ℂ) (h1 : ρ.trace = 1) (hreal : (X ρ).trace.im = 0)
  (hreset : ∀ (τ : Matrix ι ι ℂ), gap τ = τ.trace • σ) :
  PhyslibQuantumOptics.Counting.covariance A X Y gap ρ = 0
```

Hypotheses:

- `h1 : ρ.trace = 1`
- `hreal : (X ρ).trace.im = 0`
- `hreset : ∀ (τ : Matrix ι ι ℂ), gap τ = τ.trace • σ`
