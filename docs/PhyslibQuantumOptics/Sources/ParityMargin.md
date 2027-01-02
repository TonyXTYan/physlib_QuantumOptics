# A win margin with unequal parity record retention

Module `PhyslibQuantumOptics.Sources.ParityMargin`, source [`PhyslibQuantumOptics/Sources/ParityMargin.lean`](../../../PhyslibQuantumOptics/Sources/ParityMargin.lean).

A missing record is assigned even parity. When exactly one record is
missing, the positive single-mode mean of the other arm contributes
to the score. Keeping both of these terms improves the uniform game
guarantee for the finite displaced-parity example.

### `PhyslibQuantumOptics.CV.Parity.inner_margin`

Single-arm bias on the two inner settings.

```lean
theorem PhyslibQuantumOptics.CV.Parity.inner_margin :
  31 / 68 ≤
      PhyslibQuantumOptics.CV.marginal PhyslibQuantumOptics.CV.Parity.squeeze
        (PhyslibQuantumOptics.CV.alice PhyslibQuantumOptics.CV.Parity.squeeze
          PhyslibQuantumOptics.CV.Parity.width false) ∧
    31 / 68 ≤
      PhyslibQuantumOptics.CV.marginal PhyslibQuantumOptics.CV.Parity.squeeze
        (PhyslibQuantumOptics.CV.bob PhyslibQuantumOptics.CV.Parity.squeeze
          PhyslibQuantumOptics.CV.Parity.width false)
```

### `PhyslibQuantumOptics.CV.Parity.margin_score`

Score floor on the rectangle of allowed retention probabilities.
Both efficiencies refer to whole parity records after the analysis.

```lean
theorem PhyslibQuantumOptics.CV.Parity.margin_score {p q : ↑(Set.Icc 0 1)} (hp : 99 / 100 ≤ ↑p)
  (hq : 199 / 200 ≤ ↑q) :
  281 / 125 ≤
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.CV.Parity.design p q) false false
```

Hypotheses:

- `hp : 99 / 100 ≤ ↑p`
- `hq : 199 / 200 ≤ ↑q`

### `PhyslibQuantumOptics.CV.Parity.margin`

All-trial uniform game floor with at least 99% and 99.5% independent
record retention on the respective arms.

```lean
theorem PhyslibQuantumOptics.CV.Parity.margin {p q : ↑(Set.Icc 0 1)} (hp : 99 / 100 ≤ ↑p)
  (hq : 199 / 200 ≤ ↑q) :
  781 / 1000 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game (PhyslibQuantumOptics.CV.Parity.design p q)
```

Hypotheses:

- `hp : 99 / 100 ≤ ↑p`
- `hq : 199 / 200 ≤ ↑q`
