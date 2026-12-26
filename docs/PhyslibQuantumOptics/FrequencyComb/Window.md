# A finite observation of the f–2f detector

Module `PhyslibQuantumOptics.FrequencyComb.Window`, source [`PhyslibQuantumOptics/FrequencyComb/Window.lean`](../../../PhyslibQuantumOptics/FrequencyComb/Window.lean).

Multiplying the current by a reference tone and averaging over a time `T`
measures a complex amplitude. Even a perfect reference at the carrier-envelope
offset (CEO) picks up other tones when the observation is short.

* `rfReadout_eq_sum` evaluates the integral as a sum over signed RF lines.
* `rfReadout_error_le` bounds leakage from the other lines by a weighted
  sum that decreases as `1/T`.
* `filteredDetector_unity` recovers the full square-law signal for unit gain.
* `ceoReadout_error_le` compares the measured CEO amplitude with the
  coherent sum over matching optical teeth, including the gain at the CEO.

The two finite combs share a spatial mode and polarisation. The RF stage is
in steady state with a specified complex gain at each signed frequency.
For a real output, gains at opposite frequencies should be conjugates.
The observation is continuous, noiseless and starts at time zero.

### `PhyslibQuantumOptics.rfReadout`

Complex amplitude read by mixing with frequency `f` and averaging from
zero to `T`. An observation requires `0 < T`.

```lean
def PhyslibQuantumOptics.rfReadout (T f : ℝ) (E : ℝ → ℂ) : ℂ
```

Definition:

```lean
def rfReadout (T f : ℝ) (E : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..T, E t * tone (-f) t) / (T : ℂ)
```

### `PhyslibQuantumOptics.windowResponse`

Response of a rectangular window of duration `T` to a unit tone at
frequency difference `d`, in cycles per unit time.

```lean
def PhyslibQuantumOptics.windowResponse (T d : ℝ) : ℂ
```

Definition:

```lean
def windowResponse (T d : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..T, tone d t) / (T : ℂ)
```

### `PhyslibQuantumOptics.windowResponse_zero`

A tone exactly at the reference frequency has unit response.

```lean
theorem PhyslibQuantumOptics.windowResponse_zero {T : ℝ} (hT : 0 < T) :
  PhyslibQuantumOptics.windowResponse T 0 = 1
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibQuantumOptics.windowResponse_eq`

The signed frequency difference determines both the amplitude and phase
of the unwanted contribution.

```lean
theorem PhyslibQuantumOptics.windowResponse_eq {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
  PhyslibQuantumOptics.windowResponse T d =
    (PhyslibQuantumOptics.tone d T - 1) / (↑(2 * Real.pi * d) * Complex.I * ↑T)
```

Hypotheses:

- `hd : d ≠ 0`

### `PhyslibQuantumOptics.windowResponse_eq_zero`

An unwanted tone with an integer number of nonzero difference cycles
within the window contributes exactly zero.

```lean
theorem PhyslibQuantumOptics.windowResponse_eq_zero {T d : ℝ} (hd : d ≠ 0) {n : ℤ} (hn : d * T = ↑n) :
  PhyslibQuantumOptics.windowResponse T d = 0
```

Hypotheses:

- `hd : d ≠ 0`
- `hn : d * T = ↑n`

### `PhyslibQuantumOptics.norm_windowResponse_eq`

At positive duration the magnitude is the absolute value of the sinc function.

```lean
theorem PhyslibQuantumOptics.norm_windowResponse_eq {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
  ‖PhyslibQuantumOptics.windowResponse T d‖ = |Real.sin (Real.pi * d * T)| / |Real.pi * d * T|
```

Hypotheses:

- `hd : d ≠ 0`

### `PhyslibQuantumOptics.norm_windowResponse_lt_one`

Any positive observation time strictly attenuates an off-frequency tone.

```lean
theorem PhyslibQuantumOptics.norm_windowResponse_lt_one {T d : ℝ} (hT : 0 < T) (hd : d ≠ 0) :
  ‖PhyslibQuantumOptics.windowResponse T d‖ < 1
```

Hypotheses:

- `hT : 0 < T`
- `hd : d ≠ 0`

### `PhyslibQuantumOptics.norm_windowResponse_le`

Leakage per unit amplitude at a nonzero frequency difference.

```lean
theorem PhyslibQuantumOptics.norm_windowResponse_le {T d : ℝ} (hT : 0 < T) (hd : d ≠ 0) :
  ‖PhyslibQuantumOptics.windowResponse T d‖ ≤ 1 / (Real.pi * |d| * T)
```

Hypotheses:

- `hT : 0 < T`
- `hd : d ≠ 0`

### `PhyslibQuantumOptics.rfSignal`

A signal with finite signed spectrum `S` and coefficients `c`.

```lean
def PhyslibQuantumOptics.rfSignal (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
def rfSignal (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ := ∑ ν ∈ S, c ν * tone ν t
```

### `PhyslibQuantumOptics.rfReadout_eq_sum`

The readout is a coherent sum of the individual window responses.

```lean
theorem PhyslibQuantumOptics.rfReadout_eq_sum (T f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) :
  PhyslibQuantumOptics.rfReadout T f (PhyslibQuantumOptics.rfSignal S c) =
    ∑ ν ∈ S, c ν * PhyslibQuantumOptics.windowResponse T (ν - f)
```

### `PhyslibQuantumOptics.rfLeakage`

Bound on the leakage into `f` from all the other signed lines.

```lean
def PhyslibQuantumOptics.rfLeakage (T f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) : ℝ
```

Definition:

```lean
def rfLeakage (T f : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) : ℝ :=
  ∑ ν ∈ S.erase f, ‖c ν‖ / (π * |ν - f| * T)
```

### `PhyslibQuantumOptics.rfReadout_error_le`

The readout differs from the target coefficient by at most the sum of
the other amplitudes weighted by the inverse frequency separation.

```lean
theorem PhyslibQuantumOptics.rfReadout_error_le {T f : ℝ} (hT : 0 < T) {S : Finset ℝ} (hf : f ∈ S)
  (c : ℝ → ℂ) :
  ‖PhyslibQuantumOptics.rfReadout T f (PhyslibQuantumOptics.rfSignal S c) - c f‖ ≤
    PhyslibQuantumOptics.rfLeakage T f S c
```

Hypotheses:

- `hT : 0 < T`
- `hf : f ∈ S`

### `PhyslibQuantumOptics.rfReadout_gt`

A sufficient condition for the measured amplitude to clear a chosen
threshold despite all the other lines, with no assumptions on their phases.

```lean
theorem PhyslibQuantumOptics.rfReadout_gt {T f τ : ℝ} (hT : 0 < T) {S : Finset ℝ} (hf : f ∈ S) {c : ℝ → ℂ}
  (h : τ + PhyslibQuantumOptics.rfLeakage T f S c < ‖c f‖) :
  τ < ‖PhyslibQuantumOptics.rfReadout T f (PhyslibQuantumOptics.rfSignal S c)‖
```

Hypotheses:

- `hT : 0 < T`
- `hf : f ∈ S`
- `h : τ + PhyslibQuantumOptics.rfLeakage T f S c < ‖c f‖`

### `PhyslibQuantumOptics.detectorRFSet`

Frequencies to include in the finite sum for the f–2f detector. These
are candidates only. We include DC and both signs of the CEO even when
the corresponding coefficients vanish.

```lean
def PhyslibQuantumOptics.detectorRFSet (frep fceo : ℝ) (s u : Finset ℤ) : Finset ℝ
```

Definition:

```lean
def detectorRFSet (frep fceo : ℝ) (s u : Finset ℤ) : Finset ℝ :=
  let lines (v w : Finset ℤ) (f : ℝ) :=
    (v ×ˢ w).image (fun p => combLine frep f (p.2 - p.1))
  {0, fceo, -fceo} ∪ lines s s 0 ∪ lines u u 0 ∪ lines s u fceo ∪
    (lines s u fceo).image Neg.neg
```

### `PhyslibQuantumOptics.filteredDetector`

Current after an RF stage with steady-state gain `H ν` at each signed
frequency `ν`. Filtering takes place before the observation window.

```lean
def PhyslibQuantumOptics.filteredDetector (H : ℝ → ℂ) (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) :
  ℝ → ℂ
```

Definition:

```lean
def filteredDetector (H : ℝ → ℂ) (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) : ℝ → ℂ :=
  rfSignal (detectorRFSet frep fceo s u)
    (fun ν => H ν * detectorRFCoeff frep fceo s u a b ν)
```

### `PhyslibQuantumOptics.filteredDetector_unity`

With unit gain the RF sum is exactly the optical intensity, including
the self terms and both signs of the beat frequencies.

```lean
theorem PhyslibQuantumOptics.filteredDetector_unity (frep fceo : ℝ) (s u : Finset ℤ) (a b : ℤ → ℂ) (t : ℝ) :
  PhyslibQuantumOptics.filteredDetector (fun x => 1) frep fceo s u a b t =
    ↑(Complex.normSq
        (PhyslibQuantumOptics.combField frep fceo s a t +
          PhyslibQuantumOptics.combField frep (2 * fceo) u b t))
```

### `PhyslibQuantumOptics.ceoReadout_error_le`

For an offset in the open first half-band the target coefficient is
the gain times the coherent sum over the matched teeth. The leakage bound
also includes any DC, reflected and sideband contributions passed by `H`.

```lean
theorem PhyslibQuantumOptics.ceoReadout_error_le {frep fceo T : ℝ} (hpos : 0 < fceo)
  (hhalf : 2 * fceo < frep) (hT : 0 < T) (s u : Finset ℤ) (a b : ℤ → ℂ) (H : ℝ → ℂ) :
  ‖PhyslibQuantumOptics.rfReadout T fceo
          (PhyslibQuantumOptics.filteredDetector H frep fceo s u a b) -
        H fceo * PhyslibQuantumOptics.beatAmplitude (s ∩ u) a b‖ ≤
    PhyslibQuantumOptics.rfLeakage T fceo (PhyslibQuantumOptics.detectorRFSet frep fceo s u)
      fun ν => H ν * PhyslibQuantumOptics.detectorRFCoeff frep fceo s u a b ν
```

Hypotheses:

- `hpos : 0 < fceo`
- `hhalf : 2 * fceo < frep`
- `hT : 0 < T`
