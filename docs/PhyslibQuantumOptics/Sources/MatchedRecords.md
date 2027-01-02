# Matched count rates with different probabilities of silence

Module `PhyslibQuantumOptics.Sources.MatchedRecords`, source [`PhyslibQuantumOptics/Sources/MatchedRecords.lean`](../../../PhyslibQuantumOptics/Sources/MatchedRecords.lean).

## Overview

The two examples of `QuietWindows` have exactly the same expected
number of records in each live interval. These means are sums over the
joint count distributions. The recorded rate is η times the bright
rate plus b. Using the total decay rate in place of the bright rate
would count transitions into the dark level.

## Key results

* `pair_means` computes both means for a stationary state, including
  arbitrary unobserved gaps, loss and background.
* `matched_records` gives two probability laws with both means equal
  to 27/10 and separated probabilities of an empty record.

## Hypotheses

The two gates of each record use the same drive. Each source starts
in its own stationary state. The examples are specific models of the
bright and dark transitions. They do not identify a unique cause of
silence for a general source.

### `PhyslibQuantumOptics.Detector.PairMeans`

A probability on ordered count pairs with specified first moments.

```lean
structure PhyslibQuantumOptics.Detector.PairMeans (P : ℕ → ℕ → ℝ) (x y : ℝ) : Prop
```

Definition:

```lean
structure PairMeans (P : ℕ → ℕ → ℝ) (x y : ℝ) : Prop where
  /-- Nonnegative point probabilities. -/
  nonneg : ∀ n m, 0 ≤ P n m
  /-- All outcomes are retained. -/
  total : HasSum (fun p : ℕ × ℕ => P p.1 p.2) 1
  /-- First-gate mean from the joint distribution. -/
  first : HasSum (fun p : ℕ × ℕ => P p.1 p.2 * p.1) x
  /-- Second-gate mean from the same distribution. -/
  second : HasSum (fun p : ℕ × ℕ => P p.1 p.2 * p.2) y
```

### `PhyslibQuantumOptics.Detector.PairMeans.empty`

The probability of an empty pair lies in the unit interval.

```lean
theorem PhyslibQuantumOptics.Detector.PairMeans.empty {P : ℕ → ℕ → ℝ} {x y : ℝ}
  (h : PhyslibQuantumOptics.Detector.PairMeans P x y) : P 0 0 ∈ Set.Icc 0 1
```

Hypotheses:

- `h : PhyslibQuantumOptics.Detector.PairMeans P x y`

### `PhyslibQuantumOptics.Detector.pair_means`

The joint law and its first moments for any stationary finite atom.

```lean
theorem PhyslibQuantumOptics.Detector.pair_means.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {H : Matrix ι ι ℂ} (J : κ → Matrix ι ι ℂ) (a : κ) {η b T G U : ℝ}
  (hH : H.IsHermitian) (hη : η ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
  {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1)
  (hf : ∀ (t : ℝ), (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ = ρ) :
  PhyslibQuantumOptics.Detector.PairMeans (PhyslibQuantumOptics.Detector.pair H J a η b T G U ρ)
    (PhyslibQuantumOptics.Detector.countedRate J a η b ρ * T)
    (PhyslibQuantumOptics.Detector.countedRate J a η b ρ * U)
```

Hypotheses:

- `hH : H.IsHermitian`
- `hη : η ∈ Set.Icc 0 1`
- `hb : 0 ≤ b`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`
- `hρ : ρ.PosSemidef`
- `h1 : ρ.trace = 1`
- `hf : ∀ (t : ℝ), (PhyslibQuantumMechanics.Lindblad.evolve H J t) ρ = ρ`

### `PhyslibQuantumOptics.Detector.ordinary_means`

Each gate of the two-level reference has mean 27/10.

```lean
theorem PhyslibQuantumOptics.Detector.ordinary_means :
  PhyslibQuantumOptics.Detector.PairMeans (PhyslibQuantumOptics.Detector.ordinary (-1 / 2))
    (27 / 10) (27 / 10)
```

### `PhyslibQuantumOptics.Detector.shelved_means`

Each gate of the shelving source has mean 27/10 at the matched drive.

```lean
theorem PhyslibQuantumOptics.Detector.shelved_means {Ω : ℝ} (hΩ : Ω ^ 2 = 25 / 12) :
  PhyslibQuantumOptics.Detector.PairMeans (PhyslibQuantumOptics.Detector.shelved Ω) (27 / 10)
    (27 / 10)
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`

### `PhyslibQuantumOptics.Detector.matched_records`

At the nominal detuning both stationary sources give exactly 2.7
counts per gate. A pair without either a photon record or a background
count is more than seven times as likely for the shelving source.

```lean
theorem PhyslibQuantumOptics.Detector.matched_records {Ω : ℝ} (hΩ : Ω ^ 2 = 25 / 12) :
  PhyslibQuantumOptics.Detector.PairMeans (PhyslibQuantumOptics.Detector.ordinary (-1 / 2))
      (27 / 10) (27 / 10) ∧
    PhyslibQuantumOptics.Detector.PairMeans (PhyslibQuantumOptics.Detector.shelved Ω) (27 / 10)
        (27 / 10) ∧
      PhyslibQuantumOptics.Detector.ordinary (-1 / 2) 0 0 < 13 / 1000 ∧
        513 / 5000 < PhyslibQuantumOptics.Detector.shelved Ω 0 0
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`
