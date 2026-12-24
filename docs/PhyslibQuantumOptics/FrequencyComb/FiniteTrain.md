# Finite pulse trains: line shape (Dirichlet kernel)

Module `PhyslibQuantumOptics.FrequencyComb.FiniteTrain`, source [`PhyslibQuantumOptics/FrequencyComb/FiniteTrain.lean`](../../../PhyslibQuantumOptics/FrequencyComb/FiniteTrain.lean).

A real laser emits a finite number of pulses within any measurement. With pulses at `m T`,
`m ∈ s`, the spectrum is the single-pulse spectrum times an array factor,

  `𝓕 E_s ν = A_s(T (ν - f_ceo)) · ĝ ν`,   `A_s x = ∑_{m ∈ s} exp(-2π i m x)`.

For `N` consecutive pulses `A` is the Dirichlet kernel `D_N`. It equals `N` on the comb lines
(`T(ν - f_ceo) ∈ ℤ`, i.e. `ν = fₙ`), has its first zeros at `ν = fₙ ± f_rep/N` (line width
`~ f_rep / N`), and `D_N / N` tends to `1` on the lines and to `0` between them. So the spectrum
per pulse, `𝓕 E_N / N`, converges to `ĝ` on the comb lines and to `0` elsewhere.

## Model (assumptions, all explicit)

* The single pulse `g` is integrable (finite area); nothing else is assumed for the finite
  train.
* For the link to the infinite train: the pulse terms are summable at the time `t` considered.

## Results

* `fourier_trainOn`: spectrum of a finite train = array factor × pulse spectrum.
* `dirichlet_mul`: closed form `D_N(x) (e^{-2πix} - 1) = e^{-2πiNx} - 1`.
* `dirichlet_int`: `D_N = N` on the lines. `norm_dirichlet_le`: `|D_N| ≤ N`.
* `dirichlet_eq_zero`: `D_N x = 0` when `N x ∈ ℤ`, `x ∉ ℤ` (zeros at `f_rep / N` from a line).
* `norm_dirichlet_le_of_ne`: off the lines `|D_N|` is bounded independently of `N`.
* `tendsto_dirichlet_div_of_int`, `tendsto_dirichlet_div_of_not_int`: `D_N / N → 1` on lines,
  `→ 0` off lines; `tendsto_fourier_nPulseTrain_div_*` give the same for the spectrum per pulse.
* `tendsto_symmetricTrain`: symmetric finite trains (`|m| ≤ N`) converge to the infinite
  `pulseTrain` when the pulse terms are summable.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.trainOn`

A finite pulse train: pulses at `m T` with carrier phase `2π f_ceo m T`, for `m ∈ s`.

```lean
def PhyslibQuantumOptics.trainOn (g : ℝ → ℂ) (T fceo : ℝ) (s : Finset ℤ) (t : ℝ) : ℂ
```

Definition:

```lean
def trainOn (g : ℝ → ℂ) (T fceo : ℝ) (s : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ m ∈ s, tone fceo (m * T) * g (t - m * T)
```

### `PhyslibQuantumOptics.arrayFactor`

The array factor of the pulse positions `s`: `A_s x = ∑_{m ∈ s} exp(-2π i m x)`.

```lean
def PhyslibQuantumOptics.arrayFactor (s : Finset ℤ) (x : ℝ) : ℂ
```

Definition:

```lean
def arrayFactor (s : Finset ℤ) (x : ℝ) : ℂ := ∑ m ∈ s, tone (-x) m
```

### `PhyslibQuantumOptics.fourier_translate`

Translating a pulse by `a` multiplies its spectrum by `exp(-2π i ν a)`.

```lean
theorem PhyslibQuantumOptics.fourier_translate (g : ℝ → ℂ) (a ν : ℝ) :
  FourierTransform.fourier (fun v => g (v - a)) ν =
    PhyslibQuantumOptics.tone (-ν) a * FourierTransform.fourier g ν
```

### `PhyslibQuantumOptics.fourier_trainOn`

**Spectrum of a finite pulse train**: array factor times the single-pulse spectrum.

```lean
theorem PhyslibQuantumOptics.fourier_trainOn {g : ℝ → ℂ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) (T fceo : ℝ) (s : Finset ℤ) (ν : ℝ) :
  FourierTransform.fourier (PhyslibQuantumOptics.trainOn g T fceo s) ν =
    PhyslibQuantumOptics.arrayFactor s (T * (ν - fceo)) * FourierTransform.fourier g ν
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### The Dirichlet kernel

### `PhyslibQuantumOptics.dirichlet`

The Dirichlet kernel `D_N x = ∑_{m < N} exp(-2π i m x)`.

```lean
def PhyslibQuantumOptics.dirichlet (N : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
def dirichlet (N : ℕ) (x : ℝ) : ℂ := ∑ m ∈ Finset.range N, tone (-x) m
```

### `PhyslibQuantumOptics.nPulses`

`N` consecutive pulses `m = 0, …, N-1`.

```lean
def PhyslibQuantumOptics.nPulses (N : ℕ) : Finset ℤ
```

Definition:

```lean
def nPulses (N : ℕ) : Finset ℤ := (Finset.range N).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩
```

### `PhyslibQuantumOptics.arrayFactor_nPulses`

```lean
theorem PhyslibQuantumOptics.arrayFactor_nPulses (N : ℕ) (x : ℝ) :
  PhyslibQuantumOptics.arrayFactor (PhyslibQuantumOptics.nPulses N) x =
    PhyslibQuantumOptics.dirichlet N x
```

### `PhyslibQuantumOptics.fourier_nPulseTrain`

Spectrum of `N` consecutive pulses: `D_N(T(ν - f_ceo)) · ĝ ν`.

```lean
theorem PhyslibQuantumOptics.fourier_nPulseTrain {g : ℝ → ℂ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) (T fceo : ℝ) (N : ℕ) (ν : ℝ) :
  FourierTransform.fourier (PhyslibQuantumOptics.trainOn g T fceo (PhyslibQuantumOptics.nPulses N))
      ν =
    PhyslibQuantumOptics.dirichlet N (T * (ν - fceo)) * FourierTransform.fourier g ν
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibQuantumOptics.tone_natCast`

```lean
theorem PhyslibQuantumOptics.tone_natCast (f : ℝ) (m : ℕ) :
  PhyslibQuantumOptics.tone f ↑m = PhyslibQuantumOptics.tone f 1 ^ m
```

### `PhyslibQuantumOptics.tone_one_eq_one_iff`

```lean
theorem PhyslibQuantumOptics.tone_one_eq_one_iff {f : ℝ} : PhyslibQuantumOptics.tone f 1 = 1 ↔ ∃ k, f = ↑k
```

### `PhyslibQuantumOptics.dirichlet_mul`

Closed form: `D_N(x) (e^{-2πix} - 1) = e^{-2πiNx} - 1`.

```lean
theorem PhyslibQuantumOptics.dirichlet_mul (N : ℕ) (x : ℝ) :
  PhyslibQuantumOptics.dirichlet N x * (PhyslibQuantumOptics.tone (-x) 1 - 1) =
    PhyslibQuantumOptics.tone (-x) ↑N - 1
```

### `PhyslibQuantumOptics.dirichlet_int`

On a comb line the kernel is `N`: all pulses add in phase.

```lean
theorem PhyslibQuantumOptics.dirichlet_int (N : ℕ) (k : ℤ) : PhyslibQuantumOptics.dirichlet N ↑k = ↑N
```

### `PhyslibQuantumOptics.norm_dirichlet_le`

```lean
theorem PhyslibQuantumOptics.norm_dirichlet_le (N : ℕ) (x : ℝ) : ‖PhyslibQuantumOptics.dirichlet N x‖ ≤ ↑N
```

### `PhyslibQuantumOptics.tone_ne_one_of_not_int`

```lean
theorem PhyslibQuantumOptics.tone_ne_one_of_not_int {x : ℝ} (hx : ¬∃ k, x = ↑k) :
  PhyslibQuantumOptics.tone (-x) 1 ≠ 1
```

Hypotheses:

- `hx : ¬∃ k, x = ↑k`

### `PhyslibQuantumOptics.dirichlet_eq_zero`

Zeros of the line shape: `D_N x = 0` when `N x ∈ ℤ` but `x ∉ ℤ`. With `x = T(ν - f_ceo)`
the first zeros next to line `n` are at `ν = fₙ ± f_rep / N`.

```lean
theorem PhyslibQuantumOptics.dirichlet_eq_zero {N : ℕ} {x : ℝ} (hx : ¬∃ k, x = ↑k) (hN : ∃ k, ↑N * x = ↑k) :
  PhyslibQuantumOptics.dirichlet N x = 0
```

Hypotheses:

- `hx : ¬∃ k, x = ↑k`
- `hN : ∃ k, ↑N * x = ↑k`

### `PhyslibQuantumOptics.norm_dirichlet_le_of_ne`

Off the lines the kernel stays bounded as `N` grows.

```lean
theorem PhyslibQuantumOptics.norm_dirichlet_le_of_ne {x : ℝ} (hq : PhyslibQuantumOptics.tone (-x) 1 ≠ 1)
  (N : ℕ) : ‖PhyslibQuantumOptics.dirichlet N x‖ ≤ 2 / ‖PhyslibQuantumOptics.tone (-x) 1 - 1‖
```

Hypotheses:

- `hq : PhyslibQuantumOptics.tone (-x) 1 ≠ 1`

### `PhyslibQuantumOptics.tendsto_dirichlet_div_of_int`

```lean
theorem PhyslibQuantumOptics.tendsto_dirichlet_div_of_int (k : ℤ) :
  Filter.Tendsto (fun N => PhyslibQuantumOptics.dirichlet N ↑k / ↑N) Filter.atTop (nhds 1)
```

### `PhyslibQuantumOptics.tendsto_dirichlet_div_of_not_int`

```lean
theorem PhyslibQuantumOptics.tendsto_dirichlet_div_of_not_int {x : ℝ} (hx : ¬∃ k, x = ↑k) :
  Filter.Tendsto (fun N => PhyslibQuantumOptics.dirichlet N x / ↑N) Filter.atTop (nhds 0)
```

Hypotheses:

- `hx : ¬∃ k, x = ↑k`

### `PhyslibQuantumOptics.tendsto_fourier_nPulseTrain_div_of_line`

On a comb line (`T(ν - f_ceo) = k`), the spectrum per pulse tends to `ĝ ν`.

```lean
theorem PhyslibQuantumOptics.tendsto_fourier_nPulseTrain_div_of_line {g : ℝ → ℂ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) {T fceo ν : ℝ} {k : ℤ}
  (hk : T * (ν - fceo) = ↑k) :
  Filter.Tendsto
    (fun N =>
      FourierTransform.fourier
          (PhyslibQuantumOptics.trainOn g T fceo (PhyslibQuantumOptics.nPulses N)) ν /
        ↑N)
    Filter.atTop (nhds (FourierTransform.fourier g ν))
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `hk : T * (ν - fceo) = ↑k`

### `PhyslibQuantumOptics.tendsto_fourier_nPulseTrain_div_of_not_line`

Between the comb lines, the spectrum per pulse tends to `0`.

```lean
theorem PhyslibQuantumOptics.tendsto_fourier_nPulseTrain_div_of_not_line {g : ℝ → ℂ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) {T fceo ν : ℝ}
  (hx : ¬∃ k, T * (ν - fceo) = ↑k) :
  Filter.Tendsto
    (fun N =>
      FourierTransform.fourier
          (PhyslibQuantumOptics.trainOn g T fceo (PhyslibQuantumOptics.nPulses N)) ν /
        ↑N)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `hx : ¬∃ k, T * (ν - fceo) = ↑k`

### `PhyslibQuantumOptics.tendsto_symmetricTrain`

Symmetric finite trains `|m| ≤ N` converge to the infinite train when the pulse terms are
summable.

```lean
theorem PhyslibQuantumOptics.tendsto_symmetricTrain {g : ℝ → ℂ} {T fceo t : ℝ}
  (hs : Summable fun m => PhyslibQuantumOptics.tone fceo (↑m * T) * g (t - ↑m * T)) :
  Filter.Tendsto (fun N => PhyslibQuantumOptics.trainOn g T fceo (Finset.Icc (-↑N) ↑N) t)
    Filter.atTop (nhds (PhyslibQuantumOptics.pulseTrain g T fceo t))
```

Hypotheses:

- `hs : Summable fun m => PhyslibQuantumOptics.tone fceo (↑m * T) * g (t - ↑m * T)`
