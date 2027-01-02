# Recovering a comb beat with a limited detector bandwidth

Module `PhyslibQuantumOptics.FrequencyComb.Passband`, source [`PhyslibQuantumOptics/FrequencyComb/Passband.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Passband.lean).

Take a positive carrier-envelope offset (CEO) below half the repetition
rate. A filter that rejects both signs of every frequency above this limit
can leave three tones. A finite observation at the CEO
picks up DC and the negative CEO as well as the positive CEO.
Rejecting DC and observing a whole number of half-cycles removes both
unwanted contributions.

* `ceoReadout_in_band` gives the exact readout with all three terms.
* `ceoReadout_ne_zero_iff` shows that even a short observation distinguishes
  a nonzero beat from cancellation if DC is rejected and the gains at
  opposite offsets are conjugates. This criterion assumes exact arithmetic.
* `ceoReadout_half_cycles` recovers the coherent matched-tooth sum times
  the gain at the CEO, provided the filter rejects DC.
* `two_tooth_dc_leakage` shows that a cancelled beat can still give a
  nonzero readout when DC passes.

The two combs are finite, with a common spatial mode and polarisation.
The detector is square-law and the RF response is in steady state. The
band edges in the examples are ideal. We use continuous observations
without sampling, start-up transients or noise.

### `PhyslibQuantumOptics.detectorRFCoeff_neg`

The negative line is the conjugate of the positive line, including the
contributions of the two arms separately.

```lean
theorem PhyslibQuantumOptics.detectorRFCoeff_neg (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (ν : ℝ) :
  PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b (-ν) =
    (starRingEnd ℂ) (PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν)
```

### `PhyslibQuantumOptics.ceo_weighted_sum`

Only the offset pair and DC can contribute in the first half-band.
This reduction applies to any response `W` as a function of signed
frequency difference, normalised to one at zero.

```lean
theorem PhyslibQuantumOptics.ceo_weighted_sum {frep fceo : ℝ} (hpos : 0 < fceo) (hhalf : 2 * fceo < frep)
  {W H : ℝ → ℂ} (hW : W 0 = 1) (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0) (s u : Finset ℤ)
  (a b : ℤ → ℂ) :
  ∑ ν ∈ PhyslibQuantumOptics.detectorRFSet frep fceo s u,
      H ν * PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν * W (ν - fceo) =
    H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b +
        H (-fceo) * (starRingEnd ℂ) (PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b) *
          W (-2 * fceo) +
      H 0 * PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b 0 * W (-fceo)
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hW : W 0 = 1`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`

### `PhyslibQuantumOptics.ceoReadout_in_band`

In the first half-band a detector of limited bandwidth leaves just
the CEO, its reflection and DC. The two unwanted terms enter with frequency
differences `-2 fceo` and `-fceo`.

```lean
theorem PhyslibQuantumOptics.ceoReadout_in_band {frep fceo T : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ} (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0)
  (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.rfReadout T fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) =
    H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b +
        H (-fceo) * (starRingEnd ℂ) (PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b) *
          PhyslibQuantumOptics.windowResponse T (-2 * fceo) +
      H 0 * PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b 0 *
        PhyslibQuantumOptics.windowResponse T (-fceo)
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hT : 0 < T`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`

### `PhyslibQuantumOptics.ceoReadout_ne_zero_iff`

For any positive duration, a DC-rejecting filter confined to the first
half-band, with conjugate gains at opposite offsets, gives a nonzero
readout exactly when the gain and the coherent sum are both nonzero.
The reflected tone is strictly attenuated by the window, however short.

```lean
theorem PhyslibQuantumOptics.ceoReadout_ne_zero_iff {frep fceo T : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ} (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0)
  (hzero : H 0 = 0) (hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.rfReadout T fceo
        (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) ≠
      0 ↔
    H fceo ≠ 0 ∧ PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b ≠ 0
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hT : 0 < T`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hpair : H (-fceo) = (starRingEnd ℂ) (H fceo)`

### `PhyslibQuantumOptics.ceoReadout_half_cycles`

Once DC has been removed, any positive integer number of half-cycles
at the CEO recovers its coefficient times the gain.

```lean
theorem PhyslibQuantumOptics.ceoReadout_half_cycles {frep fceo T : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hT : 0 < T) {H : ℝ → ℂ} (hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0)
  (hzero : H 0 = 0) {n : ℤ} (hcycles : 2 * fceo * T = ↑n) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  PhyslibQuantumOptics.rfReadout T fceo
      (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) =
    H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hT : 0 < T`
- `hband : ∀ (ν : ℝ), frep < 2 * |ν| → H ν = 0`
- `hzero : H 0 = 0`
- `hcycles : 2 * fceo * T = ↑n`

### `PhyslibQuantumOptics.rfBand`

Ideal unit-gain passband for both signs of frequency, from `L` to `B`
inclusive. Set `L = 0` to retain DC.

```lean
def PhyslibQuantumOptics.rfBand (L B ν : ℝ) : ℂ
```

Definition:

```lean
def rfBand (L B ν : ℝ) : ℂ := if L ≤ |ν| ∧ |ν| ≤ B then 1 else 0
```

### `PhyslibQuantumOptics.rfBand_cutoff`

An upper band edge at or below half the repetition rate rejects
all frequencies of greater magnitude than half the repetition rate.

```lean
theorem PhyslibQuantumOptics.rfBand_cutoff {B frep : ℝ} (h : 2 * B ≤ frep) (L ν : ℝ) (hν : frep < 2 * |ν|) :
  PhyslibQuantumOptics.rfBand L B ν = 0
```

Hypotheses:

- `h : 2 * B ≤ frep`
- `hν : frep < 2 * |ν|`

### `PhyslibQuantumOptics.two_tooth_ceo_readout`

At 100 MHz repetition and 20 MHz offset, the two in-phase matched
pairs give amplitude two in just 25 ns with a 1–50 MHz passband. Frequencies
are in MHz and time in microseconds.

```lean
theorem PhyslibQuantumOptics.two_tooth_ceo_readout :
  PhyslibQuantumOptics.rfReadout (1 / 40) 20
      (PhyslibQuantumOptics.filteredDetector (PhyslibQuantumOptics.rfBand 1 50) 100 20 {0, 1} {0, 1}
        (fun x => 1) fun x => 1) =
    2
```

### `PhyslibQuantumOptics.two_tooth_cancel_readout`

With the signs of the doubled arm opposite, the two CEO amplitudes
cancel. For any observation duration only leakage from DC can remain if
the passband ends at 50 MHz.

```lean
theorem PhyslibQuantumOptics.two_tooth_cancel_readout {T : ℝ} (hT : 0 < T) {H : ℝ → ℂ}
  (hband : ∀ (ν : ℝ), 100 < 2 * |ν| → H ν = 0) :
  PhyslibQuantumOptics.rfReadout T 20
      (PhyslibQuantumOptics.filteredDetector H 100 20 {0, 1} {0, 1} (fun x => 1) fun k =>
        if k = 0 then 1 else -1) =
    H 0 * 4 * PhyslibQuantumOptics.windowResponse T (-20)
```

Hypotheses:

- `hT : 0 < T`
- `hband : ∀ (ν : ℝ), 100 < 2 * |ν| → H ν = 0`

### `PhyslibQuantumOptics.two_tooth_dc_leakage`

For the cancelled line, a 25 ns observation gives a nonzero reading
of `-8i/π` with a 0–50 MHz low-pass. A 1–50 MHz passband gives zero.

```lean
theorem PhyslibQuantumOptics.two_tooth_dc_leakage :
  have readBand := fun L =>
    PhyslibQuantumOptics.rfReadout (1 / 40) 20
      (PhyslibQuantumOptics.filteredDetector (PhyslibQuantumOptics.rfBand L 50) 100 20 {0, 1} {0, 1}
        (fun x => 1) fun k => if k = 0 then 1 else -1);
  readBand 0 = -8 * Complex.I / ↑Real.pi ∧ readBand 0 ≠ 0 ∧ readBand 1 = 0
```
