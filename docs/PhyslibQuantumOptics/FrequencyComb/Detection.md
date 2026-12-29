# When the finite f–2f beat survives

Module `PhyslibQuantumOptics.FrequencyComb.Detection`, source [`PhyslibQuantumOptics/FrequencyComb/Detection.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Detection.lean).

For the ideal square-law detector, the cross term is `Z + conj Z`, where
`Z = conj (A E) * B E`. Its signed RF coefficient is the sum of the terms
of `Z` at that frequency and the conjugates of its terms at the opposite
frequency. The self terms have frequencies on the repetition lattice.

* `detectorRFCoeff_reconstruct` recovers the ideal intensity at every time.
* `detectorRFCoeff_at_ceo_ne_zero_iff` gives the exact condition for a line
  at the carrier-envelope offset (CEO) strictly between zero and half the
  repetition rate. At either endpoint the contributions can coincide.
* `detectorRFCoeff_two_tooth_cancel` shows that even two perfectly
  overlapping sets of teeth can leave the whole positive half-band empty.

The coefficients group exact frequencies of finite combs in a single mode.
Detector bandwidth, sampling and noise are outside this model.

### `PhyslibQuantumOptics.crossRFCoeff`

Coefficient obtained by grouping the finite cross-term tones of
`conj_combField_mul_combField` at a given signed frequency.

```lean
def PhyslibQuantumOptics.crossRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ
```

Definition:

```lean
def crossRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  ∑ j ∈ s, ∑ k ∈ u,
    if combLine frep fceo (k - j) = ν then conj (a j) * b k else 0
```

### `PhyslibQuantumOptics.crossRFCoeff_at_ceo`

Only matching teeth enter the direct CEO coefficient. Off-diagonal
pairs give displaced copies on the repetition lattice.

```lean
theorem PhyslibQuantumOptics.crossRFCoeff_at_ceo {frep fceo : ℝ} (hf : frep ≠ 0) (s u : Finset ℤ)
  (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.crossRFCoeff frep fceo s u a b fceo =
    PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b
```

Hypotheses:

- `hf : frep ≠ 0`

### `PhyslibQuantumOptics.interferenceRFCoeff`

A signed coefficient of the physical real interference term `2 Re Z`.
The second contribution is required because the detector current is real.

```lean
def PhyslibQuantumOptics.interferenceRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ
```

Definition:

```lean
def interferenceRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  crossRFCoeff frep fceo s u a b ν + conj (crossRFCoeff frep fceo s u a b (-ν))
```

### `PhyslibQuantumOptics.interferenceRFCoeff_at_ceo`

If no opposite-frequency tooth folds into the chosen CEO, the
interference coefficient is the coherent matched-tooth sum. This condition
excludes DC and half-repetition-rate collisions. For a positive CEO below
half the repetition rate it is satisfied. The full detector has the same
coefficient whenever its self terms do not contribute at CEO.

```lean
theorem PhyslibQuantumOptics.interferenceRFCoeff_at_ceo {frep fceo : ℝ} (hf : frep ≠ 0)
  (hAlias : ∀ (m : ℤ), PhyslibQuantumOptics.combLine frep fceo m ≠ -fceo) (s u : Finset ℤ)
  (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.interferenceRFCoeff frep fceo s u a b fceo =
    PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b
```

Hypotheses:

- `hf : frep ≠ 0`
- `hAlias : ∀ (m : ℤ), PhyslibQuantumOptics.combLine frep fceo m ≠ -fceo`

### `PhyslibQuantumOptics.selfRFCoeff`

Same-arm intensity coefficient, grouping differences of the teeth of one field.
Its frequencies lie on the repetition lattice, independent of the arm's offset.

```lean
def PhyslibQuantumOptics.selfRFCoeff (frep : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (ν : ℝ) : ℂ
```

Definition:

```lean
def selfRFCoeff (frep : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (ν : ℝ) : ℂ :=
  crossRFCoeff frep 0 s s a a ν
```

### `PhyslibQuantumOptics.detectorRFCoeff`

Signed RF coefficient of the full ideal square-law signal, including self terms.

```lean
def PhyslibQuantumOptics.detectorRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ
```

Definition:

```lean
def detectorRFCoeff (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) : ℂ :=
  selfRFCoeff frep s a ν + selfRFCoeff frep u b ν +
    interferenceRFCoeff frep fceo s u a b ν
```

### `PhyslibQuantumOptics.detectorRFCoeff_reconstruct`

Summing the grouped coefficients against their tones gives exactly the
square-law intensity. The finite set `S` may include extra frequencies, provided
it contains both sets of self differences and both signs of each cross difference.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_reconstruct {frep fceo : ℝ} {s u : Finset ℤ} (a b : ℤ → ℂ)
  {S : Finset ℝ} (hs : ∀ j ∈ s, ∀ k ∈ s, PhyslibQuantumOptics.combLine frep 0 (k - j) ∈ S)
  (hu : ∀ j ∈ u, ∀ k ∈ u, PhyslibQuantumOptics.combLine frep 0 (k - j) ∈ S)
  (hc :
    ∀ j ∈ s,
      ∀ k ∈ u,
        PhyslibQuantumOptics.combLine frep fceo (k - j) ∈ S ∧
          -PhyslibQuantumOptics.combLine frep fceo (k - j) ∈ S)
  (t : ℝ) :
  ∑ ν ∈ S,
      PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν * PhyslibQuantumOptics.tone ν t =
    ↑(Complex.normSq
        (PhyslibQuantumOptics.combField frep fceo s a t +
          PhyslibQuantumOptics.combField frep (2 * fceo) u b t))
```

Hypotheses:

- `hs : ∀ j ∈ s, ∀ k ∈ s, PhyslibQuantumOptics.combLine frep 0 (k - j) ∈ S`
- `hu : ∀ j ∈ u, ∀ k ∈ u, PhyslibQuantumOptics.combLine frep 0 (k - j) ∈ S`
- `hc : ∀ j ∈ s, ∀ k ∈ u, PhyslibQuantumOptics.combLine frep fceo (k - j) ∈ S ∧ -PhyslibQuantumOptics.combLine frep fceo (k - j) ∈ S`

### `PhyslibQuantumOptics.detectorRFCoeff_at_ceo`

In the open first half-band the CEO is isolated from both self terms and
the reflected cross family, so the full coefficient equals the matched-line sum.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_at_ceo {frep fceo : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b fceo =
    PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`

### `PhyslibQuantumOptics.detectorRFCoeff_at_ceo_ne_zero_iff`

In the isolated first half-band, an ideal CEO line survives if and only
if the coherent sum over the common teeth is nonzero.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_at_ceo_ne_zero_iff {frep fceo : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b fceo ≠ 0 ↔
    PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b ≠ 0
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`

### `PhyslibQuantumOptics.detectorRFCoeff_eq_zero_off_ceo`

With the CEO strictly inside the first half-band, it is the only possible
positive tone in that band, including its upper edge.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_eq_zero_off_ceo {frep fceo ν : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hν : 0 < ν) (hle : 2 * ν ≤ frep) (hne : ν ≠ fceo) (s u : Finset ℤ)
  (a b : ℤ → ℂ) : PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν = 0
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hν : 0 < ν`
- `hle : 2 * ν ≤ frep`
- `hne : ν ≠ fceo`

### `PhyslibQuantumOptics.beatAmplitude_two_tooth_cancel`

Two overlapping tooth pairs with opposite amplitudes cancel at CEO,
even though neither pair has zero amplitude.

```lean
theorem PhyslibQuantumOptics.beatAmplitude_two_tooth_cancel :
  (PhyslibQuantumOptics.beatAmplitude {0, 1} (fun x => 1) fun k => if k = 0 then 1 else -1) = 0
```

### `PhyslibQuantumOptics.detectorRFCoeff_two_tooth_cancel`

For `f_rep = 100 MHz`, `f_ceo = 20 MHz` and opposite signs in the doubled
arm, the ideal intensity has no positive line up to and including 50 MHz.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_two_tooth_cancel {ν : ℝ} (hν : 0 < ν) (hle : ν ≤ 50) :
  PhyslibQuantumOptics.detectorRFCoeff 100 20 {0, 1} {0, 1} (fun x => 1)
      (fun k => if k = 0 then 1 else -1) ν =
    0
```

Hypotheses:

- `hν : 0 < ν`
- `hle : ν ≤ 50`

### `PhyslibQuantumOptics.detectorRFCoeff_two_tooth_sidebands`

In the cancellation example two higher-frequency lines remain.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_two_tooth_sidebands :
  have c :=
    PhyslibQuantumOptics.detectorRFCoeff 100 20 {0, 1} {0, 1} (fun x => 1) fun k =>
      if k = 0 then 1 else -1;
  c 80 = 1 ∧ c 120 = -1
```
