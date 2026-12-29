# The Eberhard efficiency boundary with two unequal detectors

Module `PhyslibQuantumOptics.Sources.Eberhard`, source [`PhyslibQuantumOptics/Sources/Eberhard.lean`](../../../PhyslibQuantumOptics/Sources/Eberhard.lean).

Prepare one photon per arm in the state proportional to r |00⟩ + |11⟩.
The first setting on both arms measures the two input ports. The second
projects onto the directions (1, √r) and (1, −√r). The two positive
amplitudes cancel at the fourth setting pair.

* `source_ch` gives the exact all-trial expression with losses and
  independent background on the two arms.
* `asymmetric_iff` gives the sharp condition 3uv > u + v for some
  member of this family to violate Clauser–Horne without background.
  The complementary bound `Law.no_violation` covers all binary
  no-signalling inputs.
* `symmetric_iff` specialises the condition to η > 2/3. The limit is
  approached by weakly entangled pairs. A product state at r = 0
  gives no positive excess.
* `example_win` and `low_efficiency_win` give explicit uniform-setting
  game probabilities with unequal losses and nonzero background.

The optical input is a pure state, the analysers are lossless, and every
heralded trial supplies the designated bits. The two detector channels
act independently of one another and of the settings.

### `PhyslibQuantumOptics.Eberhard.analyser`

The positive output projects onto the direction (1,t). The negative
output projects onto the orthogonal direction (−t,1).

```lean
def PhyslibQuantumOptics.Eberhard.analyser (t : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def analyser (t : ℝ) : BeamSplitter :=
  ⟨⟨(Real.sqrt (1 + t ^ 2) : ℂ)⁻¹ • !![1, (t : ℂ); -(t : ℂ), 1], by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (show Real.sqrt (1 + t ^ 2) ≠ 0 by positivity)
    have hq : (Real.sqrt (1 + t ^ 2) : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply] <;> field_simp <;> ring_nf <;> simp [hq]⟩⟩
```

### `PhyslibQuantumOptics.Eberhard.state`

A normalised superposition of two ways to put the photons into
corresponding input ports.

```lean
def PhyslibQuantumOptics.Eberhard.state (r : ℝ) : PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
def state (r : ℝ) : PairState := fun ij =>
  if ij.1 = ij.2 then
    ((if ij.1 = 0 then (r : ℝ) else 1) / Real.sqrt (1 + r ^ 2) : ℝ)
  else 0
```

### `PhyslibQuantumOptics.Eberhard.state_total`

The two squared input amplitudes add to one.

```lean
theorem PhyslibQuantumOptics.Eberhard.state_total (r : ℝ) :
  ∑ ij, Complex.normSq (PhyslibQuantumOptics.Eberhard.state r ij) = 1
```

### `PhyslibQuantumOptics.Eberhard.entangled`

The pair cannot be written as a product of two one-photon states
at any positive r.

```lean
theorem PhyslibQuantumOptics.Eberhard.entangled {r : ℝ} (hr : 0 < r) :
  ¬∃ f g, ∀ (i j : Fin 2), PhyslibQuantumOptics.Eberhard.state r (i, j) = f i * g j
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibQuantumOptics.Eberhard.coincidence_eq`

Positive coincidence probability for arbitrary real analyser slopes.

```lean
theorem PhyslibQuantumOptics.Eberhard.coincidence_eq (r t u : ℝ) :
  PhyslibQuantumMechanics.Bell.outProb (↑(PhyslibQuantumOptics.Eberhard.analyser t).U)
      (↑(PhyslibQuantumOptics.Eberhard.analyser u).U) (PhyslibQuantumOptics.Eberhard.state r) 0 0 =
    (r + t * u) ^ 2 / ((1 + r ^ 2) * (1 + t ^ 2) * (1 + u ^ 2))
```

### `PhyslibQuantumOptics.Eberhard.source`

Input ratio r with analyser slopes 0, √r and 0, −√r.

```lean
def PhyslibQuantumOptics.Eberhard.source (r : ℝ) : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def source (r : ℝ) : Law :=
  photons (state r) (state_total r)
    (fun x => analyser (if x then Real.sqrt r else 0))
    (fun y => analyser (if y then -Real.sqrt r else 0))
```

### `PhyslibQuantumOptics.Eberhard.share`

Probability of the weaker input branch for 0 < r < 1.

```lean
def PhyslibQuantumOptics.Eberhard.share (r : ℝ) : ℝ
```

Definition:

```lean
def share (r : ℝ) : ℝ := r ^ 2 / (1 + r ^ 2)
```

### `PhyslibQuantumOptics.Eberhard.singles`

The first analyser on each side directly observes the input labels.

```lean
theorem PhyslibQuantumOptics.Eberhard.singles (r : ℝ) :
  (PhyslibQuantumOptics.Eberhard.source r).alice false = PhyslibQuantumOptics.Eberhard.share r ∧
    (PhyslibQuantumOptics.Eberhard.source r).bob false = PhyslibQuantumOptics.Eberhard.share r
```

### `PhyslibQuantumOptics.Eberhard.biased`

The marginal is biased, excluding maximal entanglement when
the Schmidt amplitudes are unequal.

```lean
theorem PhyslibQuantumOptics.Eberhard.biased {r : ℝ} (hr : 0 < r) (hu : r < 1) :
  (PhyslibQuantumOptics.Eberhard.source r).alice false < 1 / 2
```

Hypotheses:

- `hr : 0 < r`
- `hu : r < 1`

### `PhyslibQuantumOptics.Eberhard.coincidences`

The fourth coincidence vanishes by destructive interference.

```lean
theorem PhyslibQuantumOptics.Eberhard.coincidences {r : ℝ} (hr : 0 ≤ r) :
  (PhyslibQuantumOptics.Eberhard.source r).cell false false true true =
      PhyslibQuantumOptics.Eberhard.share r ∧
    (PhyslibQuantumOptics.Eberhard.source r).cell false true true true =
        PhyslibQuantumOptics.Eberhard.share r / (1 + r) ∧
      (PhyslibQuantumOptics.Eberhard.source r).cell true false true true =
          PhyslibQuantumOptics.Eberhard.share r / (1 + r) ∧
        (PhyslibQuantumOptics.Eberhard.source r).cell true true true true = 0
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibQuantumOptics.Eberhard.source_loss`

Closed expression for loss without background.

```lean
theorem PhyslibQuantumOptics.Eberhard.source_loss {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
  (PhyslibQuantumOptics.Eberhard.source r).loss u v =
    PhyslibQuantumOptics.Eberhard.share r * (u * v * (1 + 2 / (1 + r)) - u - v)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibQuantumOptics.Eberhard.source_ch`

The complete Clauser–Horne prediction with unequal detector efficiencies
and independent backgrounds.

```lean
theorem PhyslibQuantumOptics.Eberhard.source_ch {r : ℝ} (hr : 0 ≤ r)
  (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  ((PhyslibQuantumOptics.Eberhard.source r).read A B).ch =
    (1 - A.bg) * (1 - B.bg) *
          (PhyslibQuantumOptics.Eberhard.share r *
            (A.eff * B.eff * (1 + 2 / (1 + r)) - A.eff - B.eff)) -
        A.bg * (1 - B.bg) * (1 - B.eff * PhyslibQuantumOptics.Eberhard.share r) -
      (1 - A.bg) * B.bg * (1 - A.eff * PhyslibQuantumOptics.Eberhard.share r)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibQuantumOptics.Eberhard.product_zero`

A product state at r = 0 has zero excess without background.

```lean
theorem PhyslibQuantumOptics.Eberhard.product_zero (u v : ℝ) :
  (PhyslibQuantumOptics.Eberhard.source 0).loss u v = 0
```

### `PhyslibQuantumOptics.Eberhard.product_local`

At r = 0 the source is local even with arbitrary independent
detector channels. This gives a concrete instance of the local null.

```lean
theorem PhyslibQuantumOptics.Eberhard.product_local (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  ((PhyslibQuantumOptics.Eberhard.source 0).read A B).IsLocal
```

### `PhyslibQuantumOptics.Eberhard.asymmetric_iff`

There is no violation at the efficiency boundary by any member
of this family. Above the boundary, choose a small positive input ratio.

```lean
theorem PhyslibQuantumOptics.Eberhard.asymmetric_iff {u v : ℝ} (hu : u ∈ Set.Icc 0 1)
  (hv : v ∈ Set.Icc 0 1) :
  (∃ r,
      0 < r ∧
        r < 1 ∧
          0 <
            ((PhyslibQuantumOptics.Eberhard.source r).read
                (PhyslibQuantumOptics.Eberhard.Counter.clean u hu)
                (PhyslibQuantumOptics.Eberhard.Counter.clean v hv)).ch) ↔
    u + v < 3 * u * v
```

Hypotheses:

- `hu : u ∈ Set.Icc 0 1`
- `hv : v ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.perfect_partner_iff`

A perfect partner reduces the other station's lower limit to
one half when neither detector has a background.

```lean
theorem PhyslibQuantumOptics.Eberhard.perfect_partner_iff {η : ℝ} (hη : η ∈ Set.Icc 0 1) :
  (∃ r,
      0 < r ∧
        r < 1 ∧
          0 <
            ((PhyslibQuantumOptics.Eberhard.source r).read
                (PhyslibQuantumOptics.Eberhard.Counter.clean η hη)
                (PhyslibQuantumOptics.Eberhard.Counter.clean 1 ⋯)).ch) ↔
    1 / 2 < η
```

Hypotheses:

- `hη : η ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.symmetric_iff`

With identical efficiencies, two thirds is the sharp lower limit for
violating the inequality in the absence of background.

```lean
theorem PhyslibQuantumOptics.Eberhard.symmetric_iff {η : ℝ} (hη : η ∈ Set.Icc 0 1) :
  (∃ r,
      0 < r ∧
        r < 1 ∧
          0 <
            ((PhyslibQuantumOptics.Eberhard.source r).read
                (PhyslibQuantumOptics.Eberhard.Counter.clean η hη)
                (PhyslibQuantumOptics.Eberhard.Counter.clean η hη)).ch) ↔
    2 / 3 < η
```

Hypotheses:

- `hη : η ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.critical`

Critical common efficiency for a positive input ratio.

```lean
def PhyslibQuantumOptics.Eberhard.critical (r : ℝ) : ℝ
```

Definition:

```lean
def critical (r : ℝ) : ℝ := 2 * (1 + r) / (3 + r)
```

### `PhyslibQuantumOptics.Eberhard.critical_iff`

Exact critical efficiency at a fixed ratio. The two arms have the
same efficiency and zero background.

```lean
theorem PhyslibQuantumOptics.Eberhard.critical_iff {r η : ℝ} (hr : 0 < r) (hη : η ∈ Set.Icc 0 1) :
  0 <
      ((PhyslibQuantumOptics.Eberhard.source r).read
          (PhyslibQuantumOptics.Eberhard.Counter.clean η hη)
          (PhyslibQuantumOptics.Eberhard.Counter.clean η hη)).ch ↔
    PhyslibQuantumOptics.Eberhard.critical r < η
```

Hypotheses:

- `hr : 0 < r`
- `hη : η ∈ Set.Icc 0 1`

### `PhyslibQuantumOptics.Eberhard.critical_gt`

At every positive ratio the threshold is strictly above two thirds.

```lean
theorem PhyslibQuantumOptics.Eberhard.critical_gt {r : ℝ} (hr : 0 < r) :
  2 / 3 < PhyslibQuantumOptics.Eberhard.critical r
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibQuantumOptics.Eberhard.critical_limit`

The threshold converges to two thirds as r decreases to zero.

```lean
theorem PhyslibQuantumOptics.Eberhard.critical_limit :
  Filter.Tendsto PhyslibQuantumOptics.Eberhard.critical (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3))
```

### `PhyslibQuantumOptics.Eberhard.background_limit`

As the threshold tends to two thirds the ideal signal vanishes.
The limiting score retains the penalty for background on just one arm.

```lean
theorem PhyslibQuantumOptics.Eberhard.background_limit (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  Filter.Tendsto (fun r => ((PhyslibQuantumOptics.Eberhard.source r).read A B).ch)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (-A.bg * (1 - B.bg) - (1 - A.bg) * B.bg))
```

### `PhyslibQuantumOptics.Eberhard.exampleLaw`

One pair with ratio 1/3, efficiencies 95% and 90%, and independent
per-gate background probabilities 1/10000 and 1/5000.

```lean
def PhyslibQuantumOptics.Eberhard.exampleLaw : PhyslibQuantumOptics.Eberhard.Law
```

Definition:

```lean
def exampleLaw : Law :=
  (source (1 / 3)).read
    ⟨0.95, 1 / 10000, by norm_num, by norm_num⟩
    ⟨0.90, 1 / 5000, by norm_num, by norm_num⟩
```

### `PhyslibQuantumOptics.Eberhard.example_exact`

Exact uniform-setting win probability of the example.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_exact :
  PhyslibQuantumOptics.Eberhard.exampleLaw.winProb = 2445551059 / 3200000000
```

### `PhyslibQuantumOptics.Eberhard.example_win`

A convenient lower bound for finite-sample designs.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_win : 0.764 < PhyslibQuantumOptics.Eberhard.exampleLaw.winProb
```

### `PhyslibQuantumOptics.Eberhard.example_nonlocal`

The complete example table has no setting-independent local model.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_nonlocal : ¬PhyslibQuantumOptics.Eberhard.exampleLaw.IsLocal
```

### `PhyslibQuantumOptics.Eberhard.low_efficiency_win`

Both efficiencies can be below 81% even with nonzero background.
Here r = 1/5, the efficiencies are 80% and 75%, and the background
probabilities are 1/10000 and 1/5000.

```lean
theorem PhyslibQuantumOptics.Eberhard.low_efficiency_win :
  have A := { eff := 0.80, bg := 1 / 10000, eff_mem := ⋯, bg_mem := ⋯ };
  have B := { eff := 0.75, bg := 1 / 5000, eff_mem := ⋯, bg_mem := ⋯ };
  0.7508 < ((PhyslibQuantumOptics.Eberhard.source (1 / 5)).read A B).winProb
```
