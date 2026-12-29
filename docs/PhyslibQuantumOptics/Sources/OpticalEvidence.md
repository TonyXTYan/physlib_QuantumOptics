# Monitoring a Bell test with unequal optical detectors

Module `PhyslibQuantumOptics.Sources.OpticalEvidence`, source [`PhyslibQuantumOptics/Sources/OpticalEvidence.lean`](../../../PhyslibQuantumOptics/Sources/OpticalEvidence.lean).

Start with capital one. A win multiplies it by 1 + 1/104 and a loss
by 1 − 3/104. Reject the local null when capital first reaches 20.

* `optical_false_alarm` bounds the probability of ever rejecting at 5%
  under conditional locality and uniformly random setting pairs, even
  with arbitrary memory.
* `example_miss` bounds the probability of no rejection by 21,745 trials
  at 5% under independent repetitions of `exampleLaw`, including signal
  loss, background and all missed trials.
* `example_minimum` proves 21,745 is the smallest count certified by
  the reciprocal-moment bound for this win advantage, threshold and
  example law over all constant stakes in [0,1). Other tests or sharper
  tail estimates can give different budgets.

The power calculation uses one pair per herald with amplitude ratio 1/3,
efficiencies 95% and 90%, background probabilities 1/10000 and 1/5000
and uniformly sampled settings. It requires no randomisation of the
test. The false-alarm calculation is independent of this source model.

### `PhyslibQuantumOptics.Eberhard.Law.reciprocal_eq`

The mean reciprocal factor for any optical record law and fixed stake.
Only the uniform-setting win probability is needed for this statistic.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.reciprocal_eq (p : PhyslibQuantumOptics.Eberhard.Law) (b : ℝ) :
  ∫ (z : PhyslibQuantumMechanics.CHSH.Record),
      (1 + b * PhyslibQuantumMechanics.CHSH.advantage (1 / 4) z)⁻¹ ∂p.records =
    p.winProb * (1 + b / 4)⁻¹ + (1 - p.winProb) * (1 - 3 * b / 4)⁻¹
```

### `PhyslibQuantumOptics.Eberhard.example_reciprocal`

Exact one-trial mean reciprocal in the chosen optical design.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_reciprocal :
  ∫ (z : PhyslibQuantumMechanics.CHSH.Record),
      (1 +
          1 / 26 *
            PhyslibQuantumMechanics.CHSH.advantage (1 / 4)
              z)⁻¹ ∂PhyslibQuantumOptics.Eberhard.exampleLaw.records =
    151458262319 / 151500000000
```

### `PhyslibQuantumOptics.Eberhard.example_reciprocal_floor`

A rational lower bound on that same moment, uniform over all
constant stakes allowed by the reciprocal argument.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_reciprocal_floor (b : ℝ) (hb : b ∈ Set.Ico 0 1) :
  0.9997245 ≤
    ∫ (z : PhyslibQuantumMechanics.CHSH.Record),
      (1 +
          b *
            PhyslibQuantumMechanics.CHSH.advantage (1 / 4)
              z)⁻¹ ∂PhyslibQuantumOptics.Eberhard.exampleLaw.records
```

Hypotheses:

- `hb : b ∈ Set.Ico 0 1`

### `PhyslibQuantumOptics.Eberhard.example_budget`

At the chosen stake the reciprocal inequality certifies the desired
tail bound without rounding the one-step expectation downwards.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_budget : 20 * (151458262319 / 151500000000) ^ 21745 ≤ 1 / 20
```

### `PhyslibQuantumOptics.Eberhard.example_minimum`

No smaller count satisfies the same sufficient reciprocal-moment
inequality at threshold 20, for any fixed fraction b in [0,1). This
does not lower-bound the actual miss probability of the test.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_minimum {n : ℕ} {b : ℝ} (hb : b ∈ Set.Ico 0 1)
  (h :
    20 *
        (∫ (z : PhyslibQuantumMechanics.CHSH.Record),
            (1 +
                b *
                  PhyslibQuantumMechanics.CHSH.advantage (1 / 4)
                    z)⁻¹ ∂PhyslibQuantumOptics.Eberhard.exampleLaw.records) ^
          n ≤
      1 / 20) :
  21745 ≤ n
```

Hypotheses:

- `hb : b ∈ Set.Ico 0 1`
- `h : 20 * (∫ (z : PhyslibQuantumMechanics.CHSH.Record), (1 + b * PhyslibQuantumMechanics.CHSH.advantage (1 / 4) z)⁻¹ ∂PhyslibQuantumOptics.Eberhard.exampleLaw.records) ^ n ≤ 1 / 20`

### `PhyslibQuantumOptics.Eberhard.optical_false_alarm`

For a local sequence with conditionally uniform settings the chance
of ever reaching 20 is at most 5%, regardless of memory or stopping.

```lean
theorem PhyslibQuantumOptics.Eberhard.optical_false_alarm.{u_1} {Ω : Type u_1} [m : MeasurableSpace Ω]
  {F : MeasureTheory.Filtration ℕ m} {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] (R : PhyslibQuantumMechanics.CHSH.Run F)
  (h : R.Local μ (1 / 4)) :
  μ.real
      {ω |
        ∃ n,
          20 ≤
            R.evidence (PhyslibQuantumMechanics.CHSH.constantStake F (1 / 26) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) n ω} ≤
    1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : R.Local μ (1 / 4)`

### `PhyslibQuantumOptics.Eberhard.Law.stream_false_alarm`

Independent repetitions of any local optical table also satisfy
the crossing bound. Here the strategy may use all previous records.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.stream_false_alarm (p : PhyslibQuantumOptics.Eberhard.Law)
  (h : p.IsLocal)
  (b :
    PhyslibQuantumMechanics.CHSH.Strategy
      (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record)) :
  (MeasureTheory.Measure.infinitePi fun x => p.records).real
      {ω |
        ∃ i,
          20 ≤
            (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence b
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω} ≤
    1 / 20
```

Hypotheses:

- `h : p.IsLocal`

### `PhyslibQuantumOptics.Eberhard.product_false_alarm`

A product source and independent detector channels give a concrete
null experiment for the same strategy as the asymmetric alternative.

```lean
theorem PhyslibQuantumOptics.Eberhard.product_false_alarm (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  (MeasureTheory.Measure.infinitePi fun x =>
          ((PhyslibQuantumOptics.Eberhard.source 0).read A B).records).real
      {ω |
        ∃ i,
          20 ≤
            (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) (1 / 26) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω} ≤
    1 / 20
```

### `PhyslibQuantumOptics.Eberhard.example_miss`

Independent repetitions of the asymmetric, noisy optical example
give a miss probability of at most 5% by trial 21,745.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_miss :
  (MeasureTheory.Measure.infinitePi fun x => PhyslibQuantumOptics.Eberhard.exampleLaw.records).real
      {ω |
        ∀ i ≤ 21745,
          (PhyslibQuantumMechanics.CHSH.readStream ⋯).evidence
              (PhyslibQuantumMechanics.CHSH.constantStake
                (PhyslibQuantumMechanics.CHSH.past PhyslibQuantumMechanics.CHSH.Record) (1 / 26) ⋯)
              (PhyslibQuantumMechanics.CHSH.advantage (1 / 4)) i ω <
            20} ≤
    1 / 20
```
