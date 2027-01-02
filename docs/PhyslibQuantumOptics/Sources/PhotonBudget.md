# From four misaligned analysers to monitored Bell evidence

Module `PhyslibQuantumOptics.Sources.PhotonBudget`, source [`PhyslibQuantumOptics/Sources/PhotonBudget.lean`](../../../PhyslibQuantumOptics/Sources/PhotonBudget.lean).

* `Setup.path_iff` and `Setup.linear_iff` give necessary and sufficient
  conditions for a positive Clauser–Horne score at **every** allowed
  combination of the four errors.
* `linear_win` and `path_win` certify a uniform-setting win probability
  of at least 81% with imperfect visibility, routing errors, unequal
  losses and background, for all settings inside the design tolerances.
* `false_alarm` bounds the chance of ever reaching 20 with stake 1/6 at
  5% under the conditional local null with memory and uniform settings.
* `miss` gives at most 5% misses by 1,137 trials for independent repetitions
  of any fixed optical law with at least that win probability.

The numerical design is an example. Each herald supplies one pair.
No calibration, causal separation or setting independence is inferred
from the measured score.

### `PhyslibQuantumOptics.PhotonCHSH.Setup.floorScore`

Worst recorded CHSH score for total effective phase budget θ.

```lean
def PhyslibQuantumOptics.PhotonCHSH.Setup.floorScore (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  (θ : ℝ) : ℝ
```

Definition:

```lean
def floorScore (θ : ℝ) : ℝ := s.score (2 * √2 * cos θ)
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.path_floor`

Worst-case lower bound on the recorded path score with bounded phase errors.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.path_floor (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  {ε δ : ℝ} (he : ε ≤ Real.pi / 4) (hd : δ ≤ Real.pi / 4) (a b : Bool → ℝ)
  (ha : ∀ (x : Bool), |a x| ≤ ε) (hb : ∀ (y : Bool), |b y| ≤ δ) :
  s.floorScore (ε + δ) ≤
    PhyslibQuantumMechanics.Fine.score
      (s.recorded
          (PhyslibQuantumOptics.PhotonCHSH.path (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
            (PhyslibQuantumOptics.PhotonCHSH.phaseB + b))).cell
      false false
```

Hypotheses:

- `he : ε ≤ Real.pi / 4`
- `hd : δ ≤ Real.pi / 4`
- `ha : ∀ (x : Bool), |a x| ≤ ε`
- `hb : ∀ (y : Bool), |b y| ≤ δ`

### `PhyslibQuantumOptics.PhotonCHSH.Setup.path_iff`

Exact criterion for a positive recorded Clauser–Horne score throughout the phase budgets.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.path_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup) {ε δ : ℝ}
  (he : ε ∈ Set.Icc 0 (Real.pi / 4)) (hd : δ ∈ Set.Icc 0 (Real.pi / 4)) :
  (∀ (a b : Bool → ℝ),
      (∀ (x : Bool), |a x| ≤ ε) →
        (∀ (y : Bool), |b y| ≤ δ) →
          0 <
            (s.recorded
                (PhyslibQuantumOptics.PhotonCHSH.path (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
                  (PhyslibQuantumOptics.PhotonCHSH.phaseB + b))).ch) ↔
    2 < s.floorScore (ε + δ)
```

Hypotheses:

- `he : ε ∈ Set.Icc 0 (Real.pi / 4)`
- `hd : δ ∈ Set.Icc 0 (Real.pi / 4)`

### `PhyslibQuantumOptics.PhotonCHSH.Setup.polarisation_floor`

Worst-case lower bound on the recorded Φ⁺ score with bounded angle errors.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.polarisation_floor (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  {ε δ : ℝ} (he : ε ≤ Real.pi / 8) (hd : δ ≤ Real.pi / 8) (a b : Bool → ℝ)
  (ha : ∀ (x : Bool), |a x| ≤ ε) (hb : ∀ (y : Bool), |b y| ≤ δ) :
  s.floorScore (2 * (ε + δ)) ≤
    PhyslibQuantumMechanics.Fine.score
      (s.recorded
          (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
            (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
            (PhyslibQuantumOptics.PhotonCHSH.bobAngle PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
              b))).cell
      false false
```

Hypotheses:

- `he : ε ≤ Real.pi / 8`
- `hd : δ ≤ Real.pi / 8`
- `ha : ∀ (x : Bool), |a x| ≤ ε`
- `hb : ∀ (y : Bool), |b y| ≤ δ`

### `PhyslibQuantumOptics.PhotonCHSH.Setup.linear_iff`

Exact criterion for a positive recorded Clauser–Horne score throughout the angle budgets.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.linear_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  {ε δ : ℝ} (he : ε ∈ Set.Icc 0 (Real.pi / 8)) (hd : δ ∈ Set.Icc 0 (Real.pi / 8)) :
  (∀ (a b : Bool → ℝ),
      (∀ (x : Bool), |a x| ≤ ε) →
        (∀ (y : Bool), |b y| ≤ δ) →
          0 <
            (s.recorded
                (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
                  (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
                  (PhyslibQuantumOptics.PhotonCHSH.bobAngle
                      PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
                    b))).ch) ↔
    2 < s.floorScore (2 * (ε + δ))
```

Hypotheses:

- `he : ε ∈ Set.Icc 0 (Real.pi / 8)`
- `hd : δ ∈ Set.Icc 0 (Real.pi / 8)`

### `PhyslibQuantumOptics.PhotonCHSH.design`

The example retains 98% of the input, with wrong-port probabilities
0.5% and 0.8%, efficiencies 97% and 95%, and background probabilities
0.01% and 0.02%.

```lean
def PhyslibQuantumOptics.PhotonCHSH.design : PhyslibQuantumOptics.PhotonCHSH.Setup
```

Definition:

```lean
def design : Setup :=
  ⟨0.98, 0.005, 0.008, by norm_num, by norm_num, by norm_num,
    ⟨0.97, 0.0001, by norm_num, by norm_num⟩,
    ⟨0.95, 0.0002, by norm_num, by norm_num⟩⟩
```

### `PhyslibQuantumOptics.PhotonCHSH.design_floor`

Lower bound on the reported score including misses.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.design_floor :
  2.48 ≤ PhyslibQuantumOptics.PhotonCHSH.design.floorScore 5e-2
```

### `PhyslibQuantumOptics.PhotonCHSH.path_win`

Path experiment with phase budgets of 20 and 30 milliradians.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.path_win (a b : Bool → ℝ) (ha : ∀ (x : Bool), |a x| ≤ 2e-2)
  (hb : ∀ (y : Bool), |b y| ≤ 3e-2) :
  0.81 ≤
    (PhyslibQuantumOptics.PhotonCHSH.design.recorded
        (PhyslibQuantumOptics.PhotonCHSH.path (PhyslibQuantumOptics.PhotonCHSH.phaseA + a)
          (PhyslibQuantumOptics.PhotonCHSH.phaseB + b))).winProb
```

Hypotheses:

- `ha : ∀ (x : Bool), |a x| ≤ 2e-2`
- `hb : ∀ (y : Bool), |b y| ≤ 3e-2`

### `PhyslibQuantumOptics.PhotonCHSH.linear_win`

Polarisation experiment with analyser budgets of 10 and 15 milliradians.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.linear_win (a b : Bool → ℝ) (ha : ∀ (x : Bool), |a x| ≤ 1e-2)
  (hb : ∀ (y : Bool), |b y| ≤ 15e-3) :
  0.81 ≤
    (PhyslibQuantumOptics.PhotonCHSH.design.recorded
        (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus
          (PhyslibQuantumOptics.PhotonCHSH.aliceAngle + a)
          (PhyslibQuantumOptics.PhotonCHSH.bobAngle PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus +
            b))).winProb
```

Hypotheses:

- `ha : ∀ (x : Bool), |a x| ≤ 1e-2`
- `hb : ∀ (y : Bool), |b y| ≤ 15e-3`

### `PhyslibQuantumOptics.PhotonCHSH.false_alarm`

False alarm probability for the prespecified stake with arbitrary
memory under the conditional local null.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.false_alarm.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (h : R.Local μ (1 / 4)) :
  μ.real
      {ω |
        ∃ n,
          20 ≤
            R.evidence (PhyslibQuantumMechanics.CHSH.constantStake F (1 / 6) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) n ω} ≤
    1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : R.Local μ (1 / 4)`

### `PhyslibQuantumOptics.PhotonCHSH.budget`

Exact rational bound on the threshold times the 1,137-step reciprocal moment.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.budget : 20 * (4352 / 4375) ^ 1137 ≤ 1 / 20
```

### `PhyslibQuantumOptics.PhotonCHSH.miss`

Uniform settings and independent repetitions of the same recorded law.
The floor of 81% on game wins suffices for the stated count.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.miss (p : PhyslibQuantumOptics.Eberhard.Law)
  (hp : 0.81 ≤ p.winProb) :
  (MeasureTheory.Measure.infinitePi fun x => p.records).real
      {ω |
        ∀ i ≤ 1137,
          (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) (1 / 6) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω <
            20} ≤
    1 / 20
```

Hypotheses:

- `hp : 0.81 ≤ p.winProb`
