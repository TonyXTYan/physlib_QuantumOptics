# Covariance after photon loss and background counts

Module `PhyslibQuantumOptics.Sources.DetectorCovariance`, source [`PhyslibQuantumOptics/Sources/DetectorCovariance.lean`](../../../PhyslibQuantumOptics/Sources/DetectorCovariance.lean).

## Overview

Inefficiency multiplies the mean signal by η, while background adds
bt in a gate of duration t. For disjoint gates a count from the
independent background adds no covariance. The remaining covariance
is the ideal value times the product of the two efficiencies.

## Key results

* `marked_response` gives the mean-weighted output, including the
  internal state, as an affine function of η and b.
* `covariance_response` gives the detector covariance as a function
  of the ideal covariance, for arbitrary positive input of trace one.
* `covariance_sum` identifies this value with a convergent sum over
  the measured joint distribution.

## Hypotheses

The two gates monitor a single channel. They can have different
efficiencies, different durations and different independent background
rates. The Markovian drive continues through the gap. A reset between
the gates, an event recorded in both gates or correlated detector noise
would change this calculation.

### `PhyslibQuantumOptics.Detector.tag`

State weighted by the recorded count for one gate.

```lean
def PhyslibQuantumOptics.Detector.tag.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b t : ℝ) :
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
```

Definition:

```lean
def tag (H : M) (J : κ → M) (a : κ) (η b t : ℝ) : S :=
  marked (silent H J a η b) (registered J a η b) t
```

### `PhyslibQuantumOptics.Detector.marked_response`

The gain due to actual photons is scaled by the efficiency. The
other term is the mean background times the unconditional output.

```lean
theorem PhyslibQuantumOptics.Detector.marked_response.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b t : ℝ) :
  PhyslibQuantumOptics.Detector.tag H J a η b t =
    ↑η • PhyslibQuantumOptics.Detector.tag H J a 1 0 t +
      ↑(b * t) • PhyslibQuantumMechanics.Lindblad.evolve H J t
```

### `PhyslibQuantumOptics.Detector.recordedCov`

Product moment less the product of the means with different
settings in the first and second gate.

```lean
def PhyslibQuantumOptics.Detector.recordedCov.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ) (η b μ c T G U : ℝ)
  (ρ : Matrix ι ι ℂ) : ℝ
```

Definition:

```lean
def recordedCov (H : M) (J : κ → M) (a : κ) (η b μ c T G U : ℝ) (ρ : M) : ℝ :=
  mass (tag H J a μ c U (evolve H J G (tag H J a η b T ρ))) -
    mass (tag H J a η b T ρ) * mass (tag H J a μ c U (evolve H J G (evolve H J T ρ)))
```

### `PhyslibQuantumOptics.Detector.covariance_response`

The covariance loses a factor for each arm. Additive independent
background drops out of the centred product.

```lean
theorem PhyslibQuantumOptics.Detector.covariance_response.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ] (H : Matrix ι ι ℂ) (J : κ → Matrix ι ι ℂ) (a : κ)
  (η b μ c T G U : ℝ) {ρ : Matrix ι ι ℂ} (h1 : ρ.trace = 1) :
  PhyslibQuantumOptics.Detector.recordedCov H J a η b μ c T G U ρ =
    η * μ * PhyslibQuantumOptics.Detector.recordedCov H J a 1 0 1 0 T G U ρ
```

Hypotheses:

- `h1 : ρ.trace = 1`

### `PhyslibQuantumOptics.Detector.covariance_sum`

The measured covariance is obtained by summing the centred
products over every pair of recorded counts.

```lean
theorem PhyslibQuantumOptics.Detector.covariance_sum.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η b μ c T G U : ℝ}
  (hH : H.IsHermitian) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hμ : μ ∈ Set.Icc 0 1) (hc : 0 ≤ c)
  (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
  HasSum
    (fun p =>
      PhyslibQuantumOptics.Counting.joint
            (PhyslibQuantumOptics.Detector.countWindow J a hH hη hb hT)
            (PhyslibQuantumOptics.Detector.countWindow J a hH hμ hc hU)
            (PhyslibQuantumMechanics.Lindblad.evolve H J G) ρ p.1 p.2 *
          (↑p.1 -
            PhyslibQuantumOptics.Detector.mass
              ((PhyslibQuantumOptics.Detector.tag H J a η b T) ρ)) *
        (↑p.2 -
          PhyslibQuantumOptics.Detector.mass
            ((PhyslibQuantumOptics.Detector.tag H J a μ c U)
              ((PhyslibQuantumMechanics.Lindblad.evolve H J G)
                ((PhyslibQuantumMechanics.Lindblad.evolve H J T) ρ)))))
    (η * μ * PhyslibQuantumOptics.Detector.recordedCov H J a 1 0 1 0 T G U ρ)
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ∈ Set.Icc 0 1`
- `hb : 0 ≤ b`
- `hμ : μ ∈ Set.Icc 0 1`
- `hc : 0 ≤ c`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`
