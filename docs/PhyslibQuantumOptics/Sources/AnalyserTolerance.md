# Sharp calibration tolerances for optimal Bell analysers

Module `PhyslibQuantumOptics.Sources.AnalyserTolerance`, source [`PhyslibQuantumOptics/Sources/AnalyserTolerance.lean`](../../../PhyslibQuantumOptics/Sources/AnalyserTolerance.lean).

Each setting may have a different error. Suppose both phase errors on
Alice's side have magnitude at most ε and both on Bob's side at most δ,
with each bound at most π/4. Then the smallest possible signed CHSH
score for the path experiment is 2√2 cos(ε + δ). It occurs when the four
errors use the full budgets with the same sign.

* `phase_floor` permits unrelated errors at the four settings.
* `phase_offset` checks attainability and cancellation of opposite offsets.
* `path_robust_iff` gives the exact condition for a guaranteed violation.
* `linear_robust_iff` halves the angular tolerance for Φ⁺ polarisation
  analysers. The dangerous offsets there have opposite signs.

The errors concern the measurement axes or the interferometer phases.
Half-wave plate axis errors are doubled again in the analyser angles.
The input and detectors are ideal here.

### `PhyslibQuantumOptics.PhotonCHSH.phase_floor`

Each phase can vary independently within the specified station budget.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.phase_floor {ε δ : ℝ} (he : ε ≤ Real.pi / 4) (hd : δ ≤ Real.pi / 4)
  (a b : Bool → ℝ) (ha : ∀ (x : Bool), |a x| ≤ ε) (hb : ∀ (y : Bool), |b y| ≤ δ) :
  2 * √2 * Real.cos (ε + δ) ≤
    PhyslibQuantumOptics.PhotonCHSH.phaseScore (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
      (PhyslibQuantumOptics.PhotonCHSH.phaseB + b)
```

Hypotheses:

- `he : ε ≤ Real.pi / 4`
- `hd : δ ≤ Real.pi / 4`
- `ha : ∀ (x : Bool), |a x| ≤ ε`
- `hb : ∀ (y : Bool), |b y| ≤ δ`

### `PhyslibQuantumOptics.PhotonCHSH.phase_offset`

At constant phase offsets the reduction factor is exactly the cosine of
their sum. This gives the lower bound with equality for same-sign extremes.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.phase_offset (ε δ : ℝ) :
  PhyslibQuantumOptics.PhotonCHSH.phaseScore (PhyslibQuantumOptics.PhotonCHSH.phaseA + fun x => ε)
      (PhyslibQuantumOptics.PhotonCHSH.phaseB + fun x => δ) =
    2 * √2 * Real.cos (ε + δ)
```

### `PhyslibQuantumOptics.PhotonCHSH.path_robust_iff`

Exact tolerance in the sum of the two phase budgets.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_robust_iff {ε δ : ℝ} (he : ε ∈ Set.Icc 0 (Real.pi / 4))
  (hd : δ ∈ Set.Icc 0 (Real.pi / 4)) :
  (∀ (a b : Bool → ℝ),
      (∀ (x : Bool), |a x| ≤ ε) →
        (∀ (y : Bool), |b y| ≤ δ) →
          2 <
            PhyslibQuantumMechanics.Fine.score
              (PhyslibQuantumOptics.PhotonCHSH.path (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
                  (PhyslibQuantumOptics.PhotonCHSH.phaseB + b)).cell
              false false) ↔
    ε + δ < Real.pi / 4
```

Hypotheses:

- `he : ε ∈ Set.Icc 0 (Real.pi / 4)`
- `hd : δ ∈ Set.Icc 0 (Real.pi / 4)`

### `PhyslibQuantumOptics.PhotonCHSH.linear_shifted`

The phase errors are twice the angular errors, with reversed orientation for Bob on Φ⁺.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_shifted (a b : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
          (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
          (PhyslibQuantumOptics.PhotonCHSH.bobAngle PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
            b)).cell
      false false =
    PhyslibQuantumOptics.PhotonCHSH.phaseScore
      (PhyslibQuantumOptics.PhotonCHSH.phaseA + fun x => 2 * a x)
      (PhyslibQuantumOptics.PhotonCHSH.phaseB + fun y => -(2 * b y))
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_floor`

For the Φ⁺ state, independent analyser errors affect the score at
twice the angular scale of the phase errors.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_floor {ε δ : ℝ} (he : ε ≤ Real.pi / 8) (hd : δ ≤ Real.pi / 8)
  (a b : Bool → ℝ) (ha : ∀ (x : Bool), |a x| ≤ ε) (hb : ∀ (y : Bool), |b y| ≤ δ) :
  2 * √2 * Real.cos (2 * (ε + δ)) ≤
    PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
          (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
          (PhyslibQuantumOptics.PhotonCHSH.bobAngle PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
            b)).cell
      false false
```

Hypotheses:

- `he : ε ≤ Real.pi / 8`
- `hd : δ ≤ Real.pi / 8`
- `ha : ∀ (x : Bool), |a x| ≤ ε`
- `hb : ∀ (y : Bool), |b y| ≤ δ`

### `PhyslibQuantumOptics.PhotonCHSH.linear_offset`

The worst offsets for the Φ⁺ polarisation analyser have opposite signs.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_offset (ε δ : ℝ) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
          (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + fun x => ε)
          (PhyslibQuantumOptics.PhotonCHSH.bobAngle PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
            fun x => -δ)).cell
      false false =
    2 * √2 * Real.cos (2 * (ε + δ))
```

### `PhyslibQuantumOptics.PhotonCHSH.linear_robust_iff`

Exact tolerance in the sum of the two linear analyser budgets.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_robust_iff {ε δ : ℝ} (he : ε ∈ Set.Icc 0 (Real.pi / 8))
  (hd : δ ∈ Set.Icc 0 (Real.pi / 8)) :
  (∀ (a b : Bool → ℝ),
      (∀ (x : Bool), |a x| ≤ ε) →
        (∀ (y : Bool), |b y| ≤ δ) →
          2 <
            PhyslibQuantumMechanics.Fine.score
              (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
                  (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
                  (PhyslibQuantumOptics.PhotonCHSH.bobAngle
                      PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
                    b)).cell
              false false) ↔
    ε + δ < Real.pi / 8
```

Hypotheses:

- `he : ε ∈ Set.Icc 0 (Real.pi / 8)`
- `hd : δ ∈ Set.Icc 0 (Real.pi / 8)`
