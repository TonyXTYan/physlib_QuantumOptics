# The two-mode squeezed vacuum, from the squeezing Hamiltonian

Module `PhyslibQuantumOptics.Sources.SqueezedVacuum`, source [`PhyslibQuantumOptics/Sources/SqueezedVacuum.lean`](../../../PhyslibQuantumOptics/Sources/SqueezedVacuum.lean).

## Overview

A pair source (parametric down-conversion, or a collision of two condensates with undepleted
pumps) creates and destroys pairs in two modes `a`, `b`:

  `H = i ħ κ (u a†b† - ū ab)`,  `|u| = 1`.

This file solves the Schrödinger equation for this Hamiltonian starting from the vacuum, in the
number basis `|m, n⟩` of `ℓ²(ℕ × ℕ)`, and reads off the pair statistics. The thermal distribution
that `PairStatistics.lean` starts from is thereby derived.

## Results

* `lowerS_raiseS`, `lowerI_raiseI` : the operators used satisfy `[a, a†] = 1`, `[b, b†] = 1`.
* `tmsv r u` : the state `(1/cosh r) ∑ₙ (u tanh r)ⁿ |n, n⟩`, a unit vector (`norm_tmsv`).
* `tmsv_isSqueezeSolution` : `ψ(t) = tmsv (κt) u` solves `ψ' = κ (u a†b† - ū ab) ψ`, with the
  derivative taken in the norm of `ℓ²`, and `tmsv 0 u` is the vacuum.
* `IsSqueezeSolution.unique`, `eq_tmsv_of_isSqueezeSolution` : **uniqueness.** It is the only
  solution starting from the vacuum. The Hamiltonian is unbounded; the proof is that the
  boundary terms in `⟨ψ, Hψ⟩ - ⟨Hψ, ψ⟩` grow at most like `N` times a summable sequence, and
  `∑ 1/N = ∞`.
* `normSq_tmsv` : `P(m, n) = δₘₙ pairProb (tanh² r) n`; `pairStatistics_of_squeezing` puts the two
  together.
* `hasSum_tmsv_iff`, `hasSum_marginal_tmsv`, `mean_tmsv`, `g2_tmsv`, `heraldProb_tmsv` : the
  results of `PairStatistics.lean` for the state itself: each arm alone is thermal with mean
  `sinh² r`, `g⁽²⁾ = 2`, and the herald probability.
* `crossCorrelation_tmsv` : `⟨n_a n_b⟩ / (⟨n_a⟩⟨n_b⟩) = 2 + 1/sinh² r`.

## Hypotheses

Undepleted pump (constant `κ`), exactly one pair of modes, no loss inside the source, vacuum at
the start.

## A. Two modes in the number basis

### `PhyslibQuantumOptics.TwoMode`

Square-summable amplitudes of the number states `|m, n⟩` of two modes.

```lean
abbrev PhyslibQuantumOptics.TwoMode : AddSubgroup (PreLp fun x => ℂ)
```

Definition:

```lean
noncomputable abbrev TwoMode := lp (fun _ : ℕ × ℕ => ℂ) 2
```

### `PhyslibQuantumOptics.lowerS`

Annihilation operator of the first (signal) mode, on amplitudes: `a|m+1, n⟩ = √(m+1)|m, n⟩`.

```lean
def PhyslibQuantumOptics.lowerS (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ
```

Definition:

```lean
noncomputable def lowerS (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (Real.sqrt (p.1 + 1) : ℂ) * c (p.1 + 1, p.2)
```

### `PhyslibQuantumOptics.lowerI`

Annihilation operator of the second (idler) mode, on amplitudes.

```lean
def PhyslibQuantumOptics.lowerI (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ
```

Definition:

```lean
noncomputable def lowerI (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (Real.sqrt (p.2 + 1) : ℂ) * c (p.1, p.2 + 1)
```

### `PhyslibQuantumOptics.raiseS`

Creation operator of the first mode, on amplitudes: `a†|m, n⟩ = √(m+1)|m+1, n⟩`.

```lean
def PhyslibQuantumOptics.raiseS (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
```

Definition:

```lean
noncomputable def raiseS (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (0, _) => 0
  | (m + 1, n) => (Real.sqrt (m + 1) : ℂ) * c (m, n)
```

### `PhyslibQuantumOptics.raiseI`

Creation operator of the second mode, on amplitudes.

```lean
def PhyslibQuantumOptics.raiseI (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
```

Definition:

```lean
noncomputable def raiseI (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (_, 0) => 0
  | (m, n + 1) => (Real.sqrt (n + 1) : ℂ) * c (m, n)
```

### `PhyslibQuantumOptics.lowerS_raiseS`

`a a† - a† a = 1`.

```lean
theorem PhyslibQuantumOptics.lowerS_raiseS (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
  PhyslibQuantumOptics.lowerS (PhyslibQuantumOptics.raiseS c) p -
      PhyslibQuantumOptics.raiseS (PhyslibQuantumOptics.lowerS c) p =
    c p
```

### `PhyslibQuantumOptics.lowerI_raiseI`

`b b† - b† b = 1`.

```lean
theorem PhyslibQuantumOptics.lowerI_raiseI (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
  PhyslibQuantumOptics.lowerI (PhyslibQuantumOptics.raiseI c) p -
      PhyslibQuantumOptics.raiseI (PhyslibQuantumOptics.lowerI c) p =
    c p
```

### `PhyslibQuantumOptics.squeezeGen`

The generator `-(i/ħ)H = κ (u a†b† - ū ab)` of the squeezing Hamiltonian, on amplitudes.

```lean
def PhyslibQuantumOptics.squeezeGen (κ : ℝ) (u : ℂ) (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ
```

Definition:

```lean
noncomputable def squeezeGen (κ : ℝ) (u : ℂ) (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  κ * (u * raiseS (raiseI c) p - conj u * lowerS (lowerI c) p)
```

### `PhyslibQuantumOptics.IsSqueezeSolution`

`ψ` solves `ψ' = κ (u a†b† - ū ab) ψ` in `ℓ²(ℕ × ℕ)`.

```lean
def PhyslibQuantumOptics.IsSqueezeSolution (κ : ℝ) (u : ℂ) (ψ : ℝ → ↥PhyslibQuantumOptics.TwoMode) :
  Prop
```

Definition:

```lean
def IsSqueezeSolution (κ : ℝ) (u : ℂ) (ψ : ℝ → TwoMode) : Prop :=
  ∃ η : ℝ → TwoMode, ∀ t, HasDerivAt ψ (η t) t ∧ ∀ p, η t p = squeezeGen κ u (ψ t) p
```

### `PhyslibQuantumOptics.vacuum`

The vacuum `|0, 0⟩`.

```lean
def PhyslibQuantumOptics.vacuum : ↥PhyslibQuantumOptics.TwoMode
```

Definition:

```lean
noncomputable def vacuum : TwoMode := lp.single 2 (0, 0) 1
```

## B. The squeezed vacuum

### `PhyslibQuantumOptics.tmsvAmp`

Amplitude `(u tanh r)ⁿ / cosh r` of `|n, n⟩`.

```lean
def PhyslibQuantumOptics.tmsvAmp (r : ℝ) (u : ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
noncomputable def tmsvAmp (r : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  ((Real.tanh r ^ n / Real.cosh r : ℝ) : ℂ) * u ^ n
```

### `PhyslibQuantumOptics.tanh_sq_nonneg`

The squeezing parameter `q = tanh² r`.

```lean
theorem PhyslibQuantumOptics.tanh_sq_nonneg (r : ℝ) : 0 ≤ Real.tanh r ^ 2
```

### `PhyslibQuantumOptics.tanh_sq_eq`

```lean
theorem PhyslibQuantumOptics.tanh_sq_eq (r : ℝ) : 1 - Real.tanh r ^ 2 = 1 / Real.cosh r ^ 2
```

### `PhyslibQuantumOptics.tanh_sq_lt_one`

```lean
theorem PhyslibQuantumOptics.tanh_sq_lt_one (r : ℝ) : Real.tanh r ^ 2 < 1
```

### `PhyslibQuantumOptics.normSq_tmsvAmp`

```lean
theorem PhyslibQuantumOptics.normSq_tmsvAmp (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
  ‖PhyslibQuantumOptics.tmsvAmp r u n‖ ^ 2 = PhyslibQuantumOptics.pairProb (Real.tanh r ^ 2) n
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.diagIdx`

The diagonal `n ↦ |n, n⟩`.

```lean
def PhyslibQuantumOptics.diagIdx (n : ℕ) : ℕ × ℕ
```

Definition:

```lean
def diagIdx (n : ℕ) : ℕ × ℕ := (n, n)
```

### `PhyslibQuantumOptics.diagIdx_injective`

```lean
theorem PhyslibQuantumOptics.diagIdx_injective : Function.Injective PhyslibQuantumOptics.diagIdx
```

### `PhyslibQuantumOptics.mem_range_diagIdx`

```lean
theorem PhyslibQuantumOptics.mem_range_diagIdx {p : ℕ × ℕ} :
  p ∈ Set.range PhyslibQuantumOptics.diagIdx ↔ p.1 = p.2
```

### `PhyslibQuantumOptics.hasSum_diag_iff`

Sums over `|m, n⟩` of terms that vanish off the diagonal.

```lean
theorem PhyslibQuantumOptics.hasSum_diag_iff.{u_1} {α : Type u_1} [AddCommMonoid α] [TopologicalSpace α]
  {f : ℕ × ℕ → α} {s : α} (hf : ∀ (p : ℕ × ℕ), p.1 ≠ p.2 → f p = 0) :
  HasSum (fun n => f (n, n)) s ↔ HasSum f s
```

Hypotheses:

- `hf : ∀ (p : ℕ × ℕ), p.1 ≠ p.2 → f p = 0`

### `PhyslibQuantumOptics.tmsvFun`

Amplitudes of the two-mode squeezed vacuum.

```lean
def PhyslibQuantumOptics.tmsvFun (r : ℝ) (u : ℂ) (p : ℕ × ℕ) : ℂ
```

Definition:

```lean
noncomputable def tmsvFun (r : ℝ) (u : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then tmsvAmp r u p.2 else 0
```

### `PhyslibQuantumOptics.hasSum_norm_sq_tmsvFun`

```lean
theorem PhyslibQuantumOptics.hasSum_norm_sq_tmsvFun (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  HasSum (fun p => ‖PhyslibQuantumOptics.tmsvFun r u p‖ ^ 2) 1
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.memℓp_tmsvFun`

```lean
theorem PhyslibQuantumOptics.memℓp_tmsvFun (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
  Memℓp (PhyslibQuantumOptics.tmsvFun r u) 2
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.tmsv`

**The two-mode squeezed vacuum** `(1/cosh r) ∑ₙ (u tanh r)ⁿ |n, n⟩`, `|u| = 1`.

```lean
def PhyslibQuantumOptics.tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) : ↥PhyslibQuantumOptics.TwoMode
```

Definition:

```lean
noncomputable def tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) : TwoMode := ⟨tmsvFun r u, memℓp_tmsvFun r hu⟩
```

### `PhyslibQuantumOptics.tmsv_apply`

```lean
theorem PhyslibQuantumOptics.tmsv_apply (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (p : ℕ × ℕ) :
  ↑(PhyslibQuantumOptics.tmsv r u hu) p = PhyslibQuantumOptics.tmsvFun r u p
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.hasSum_norm_sq_twoMode`

```lean
theorem PhyslibQuantumOptics.hasSum_norm_sq_twoMode (e : ↥PhyslibQuantumOptics.TwoMode) :
  HasSum (fun p => ‖↑e p‖ ^ 2) (‖e‖ ^ 2)
```

### `PhyslibQuantumOptics.norm_tmsv`

The squeezed vacuum is normalised.

```lean
theorem PhyslibQuantumOptics.norm_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  ‖PhyslibQuantumOptics.tmsv r u hu‖ = 1
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.tmsv_zero`

```lean
theorem PhyslibQuantumOptics.tmsv_zero (u : ℂ) (hu : ‖u‖ = 1) :
  PhyslibQuantumOptics.tmsv 0 u hu = PhyslibQuantumOptics.vacuum
```

Hypotheses:

- `hu : ‖u‖ = 1`

## C. It solves the Schrödinger equation

### `PhyslibQuantumOptics.tmsvAmp'`

Derivative of the amplitude of `|n, n⟩` with respect to `r`.

```lean
def PhyslibQuantumOptics.tmsvAmp' (r : ℝ) (u : ℂ) (n : ℕ) : ℂ
```

Definition:

```lean
noncomputable def tmsvAmp' (r : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  (((n * Real.tanh r ^ (n - 1) - (n + 1) * Real.tanh r ^ (n + 1)) / Real.cosh r : ℝ) : ℂ) * u ^ n
```

### `PhyslibQuantumOptics.hasDerivAt_tanh'`

```lean
theorem PhyslibQuantumOptics.hasDerivAt_tanh' (r : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh r ^ 2) r
```

### `PhyslibQuantumOptics.hasDerivAt_tmsvAmp`

```lean
theorem PhyslibQuantumOptics.hasDerivAt_tmsvAmp (r : ℝ) (u : ℂ) (n : ℕ) :
  HasDerivAt (fun s => PhyslibQuantumOptics.tmsvAmp s u n) (PhyslibQuantumOptics.tmsvAmp' r u n) r
```

### `PhyslibQuantumOptics.tmsvAmp'_eq`

`tmsvAmp'` is the squeezing generator applied to the state.

```lean
theorem PhyslibQuantumOptics.tmsvAmp'_eq (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
  PhyslibQuantumOptics.tmsvAmp' r u n =
    PhyslibQuantumOptics.squeezeGen 1 u (PhyslibQuantumOptics.tmsvFun r u) (n, n)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.squeezeGen_tmsvFun_of_ne`

```lean
theorem PhyslibQuantumOptics.squeezeGen_tmsvFun_of_ne (κ r : ℝ) (u : ℂ) {p : ℕ × ℕ} (hp : p.1 ≠ p.2) :
  PhyslibQuantumOptics.squeezeGen κ u (PhyslibQuantumOptics.tmsvFun r u) p = 0
```

Hypotheses:

- `hp : p.1 ≠ p.2`

### `PhyslibQuantumOptics.abs_tanh_lt_of_abs_lt`

```lean
theorem PhyslibQuantumOptics.abs_tanh_lt_of_abs_lt {r R : ℝ} (h : |r| < R) : |Real.tanh r| ≤ Real.tanh R
```

Hypotheses:

- `h : |r| < R`

### `PhyslibQuantumOptics.hasSum_single_tmsv`

```lean
theorem PhyslibQuantumOptics.hasSum_single_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  HasSum (fun n => lp.single 2 (n, n) (PhyslibQuantumOptics.tmsvAmp r u n))
    (PhyslibQuantumOptics.tmsv r u hu)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.hasDerivAt_tmsv`

The derivative of the squeezed vacuum with respect to `r`, in the norm of `ℓ²`.

```lean
theorem PhyslibQuantumOptics.hasDerivAt_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  ∃ η,
    HasDerivAt (fun s => PhyslibQuantumOptics.tmsv s u hu) η r ∧
      ∀ (p : ℕ × ℕ),
        ↑η p = PhyslibQuantumOptics.squeezeGen 1 u (↑(PhyslibQuantumOptics.tmsv r u hu)) p
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.tmsv_isSqueezeSolution`

**The squeezed vacuum solves the Schrödinger equation** of the squeezing Hamiltonian.

```lean
theorem PhyslibQuantumOptics.tmsv_isSqueezeSolution (κ : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  PhyslibQuantumOptics.IsSqueezeSolution κ u fun t => PhyslibQuantumOptics.tmsv (κ * t) u hu
```

Hypotheses:

- `hu : ‖u‖ = 1`

## D. Uniqueness

### `PhyslibQuantumOptics.limit_zero_of_le_mul_summable`

If `|a N| ≤ N b N` with `b ≥ 0` summable, and `a` converges, its limit is `0`
(because `∑ 1/N = ∞`).

```lean
theorem PhyslibQuantumOptics.limit_zero_of_le_mul_summable {a b : ℕ → ℝ} {L : ℝ} (hb : Summable b)
  (hab : ∀ (N : ℕ), |a N| ≤ ↑N * b N) (ha : Filter.Tendsto a Filter.atTop (nhds L)) : L = 0
```

Hypotheses:

- `hb : Summable b`
- `hab : ∀ (N : ℕ), |a N| ≤ ↑N * b N`
- `ha : Filter.Tendsto a Filter.atTop (nhds L)`

### `PhyslibQuantumOptics.box`

The box `{0, …, N-1}²` of number states.

```lean
def PhyslibQuantumOptics.box (N : ℕ) : Finset (ℕ × ℕ)
```

Definition:

```lean
def box (N : ℕ) : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
```

### `PhyslibQuantumOptics.mem_box`

```lean
theorem PhyslibQuantumOptics.mem_box {N : ℕ} {p : ℕ × ℕ} :
  p ∈ PhyslibQuantumOptics.box N ↔ p.1 < N ∧ p.2 < N
```

### `PhyslibQuantumOptics.tendsto_box`

```lean
theorem PhyslibQuantumOptics.tendsto_box : Filter.Tendsto PhyslibQuantumOptics.box Filter.atTop Filter.atTop
```

### `PhyslibQuantumOptics.sum_box_succ`

Sum over the box of a function that vanishes on the axes.

```lean
theorem PhyslibQuantumOptics.sum_box_succ {f : ℕ × ℕ → ℝ} (h1 : ∀ (n : ℕ), f (0, n) = 0)
  (h2 : ∀ (m : ℕ), f (m, 0) = 0) (N : ℕ) :
  ∑ p ∈ PhyslibQuantumOptics.box (N + 1), f p =
    ∑ p ∈ PhyslibQuantumOptics.box N, f (p.1 + 1, p.2 + 1)
```

Hypotheses:

- `h1 : ∀ (n : ℕ), f (0, n) = 0`
- `h2 : ∀ (m : ℕ), f (m, 0) = 0`

### `PhyslibQuantumOptics.re_inner_squeezeGen`

**The squeezing Hamiltonian is symmetric on `ℓ²`**: `Re⟨e, g⟩ = 0` when `g ∈ ℓ²` is the
generator applied to `e ∈ ℓ²`.

```lean
theorem PhyslibQuantumOptics.re_inner_squeezeGen (κ : ℝ) (u : ℂ) {e g : ↥PhyslibQuantumOptics.TwoMode}
  (hg : ∀ (p : ℕ × ℕ), ↑g p = PhyslibQuantumOptics.squeezeGen κ u (↑e) p) : (inner ℂ e g).re = 0
```

Hypotheses:

- `hg : ∀ (p : ℕ × ℕ), ↑g p = PhyslibQuantumOptics.squeezeGen κ u (↑e) p`

### `PhyslibQuantumOptics.squeezeGen_sub`

```lean
theorem PhyslibQuantumOptics.squeezeGen_sub (κ : ℝ) (u : ℂ) (c d : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
  PhyslibQuantumOptics.squeezeGen κ u (c - d) p =
    PhyslibQuantumOptics.squeezeGen κ u c p - PhyslibQuantumOptics.squeezeGen κ u d p
```

### `PhyslibQuantumOptics.IsSqueezeSolution.unique`

**Uniqueness.** Two solutions of the squeezing Schrödinger equation with the same initial
state agree at all times.

```lean
theorem PhyslibQuantumOptics.IsSqueezeSolution.unique {κ : ℝ} {u : ℂ}
  {ψ χ : ℝ → ↥PhyslibQuantumOptics.TwoMode} (hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ)
  (hχ : PhyslibQuantumOptics.IsSqueezeSolution κ u χ) (h0 : ψ 0 = χ 0) (t : ℝ) : ψ t = χ t
```

Hypotheses:

- `hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ`
- `hχ : PhyslibQuantumOptics.IsSqueezeSolution κ u χ`
- `h0 : ψ 0 = χ 0`

### `PhyslibQuantumOptics.eq_tmsv_of_isSqueezeSolution`

**The pair source.** Every solution starting from the vacuum is the two-mode squeezed vacuum
with squeezing parameter `r = κt`.

```lean
theorem PhyslibQuantumOptics.eq_tmsv_of_isSqueezeSolution {κ : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
  {ψ : ℝ → ↥PhyslibQuantumOptics.TwoMode} (hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ)
  (h0 : ψ 0 = PhyslibQuantumOptics.vacuum) (t : ℝ) : ψ t = PhyslibQuantumOptics.tmsv (κ * t) u hu
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ`
- `h0 : ψ 0 = PhyslibQuantumOptics.vacuum`

## E. Pair statistics of the state

### `PhyslibQuantumOptics.normSq_tmsv`

**Born rule for the squeezed vacuum**: the two modes always hold equal numbers, and the pair
number has the thermal distribution `pairProb (tanh² r)` of `PairStatistics.lean`.

```lean
theorem PhyslibQuantumOptics.normSq_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (m n : ℕ) :
  ‖↑(PhyslibQuantumOptics.tmsv r u hu) (m, n)‖ ^ 2 =
    if m = n then PhyslibQuantumOptics.pairProb (Real.tanh r ^ 2) n else 0
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.pairStatistics_of_squeezing`

**The thermal pair statistics, derived.** For a source with the squeezing Hamiltonian that
starts in the vacuum, the probability of `m` signal and `n` idler quanta at time `t` is
`δₘₙ (1 - q) qⁿ` with `q = tanh²(κt)`.

```lean
theorem PhyslibQuantumOptics.pairStatistics_of_squeezing {κ : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
  {ψ : ℝ → ↥PhyslibQuantumOptics.TwoMode} (hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ)
  (h0 : ψ 0 = PhyslibQuantumOptics.vacuum) (t : ℝ) (m n : ℕ) :
  ‖↑(ψ t) (m, n)‖ ^ 2 = if m = n then PhyslibQuantumOptics.pairProb (Real.tanh (κ * t) ^ 2) n else 0
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `hψ : PhyslibQuantumOptics.IsSqueezeSolution κ u ψ`
- `h0 : ψ 0 = PhyslibQuantumOptics.vacuum`

### `PhyslibQuantumOptics.hasSum_tmsv_iff`

Averages over the state are averages over the pair number.

```lean
theorem PhyslibQuantumOptics.hasSum_tmsv_iff (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (f : ℕ × ℕ → ℝ) (s : ℝ) :
  HasSum (fun p => f p * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) s ↔
    HasSum (fun n => f (n, n) * PhyslibQuantumOptics.pairProb (Real.tanh r ^ 2) n) s
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.hasSum_marginal_tmsv`

One mode on its own is thermal: `∑ₙ P(m, n) = (1 - q) qᵐ`.

```lean
theorem PhyslibQuantumOptics.hasSum_marginal_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (m : ℕ) :
  HasSum (fun n => ‖↑(PhyslibQuantumOptics.tmsv r u hu) (m, n)‖ ^ 2)
    (PhyslibQuantumOptics.pairProb (Real.tanh r ^ 2) m)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.tanh_sq_div`

```lean
theorem PhyslibQuantumOptics.tanh_sq_div (r : ℝ) : Real.tanh r ^ 2 / (1 - Real.tanh r ^ 2) = Real.sinh r ^ 2
```

### `PhyslibQuantumOptics.mean_tmsv`

Mean number in the first mode: `sinh² r`.

```lean
theorem PhyslibQuantumOptics.mean_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  HasSum (fun p => ↑p.1 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) (Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.mean_tmsv'`

Mean number in the second mode: `sinh² r`.

```lean
theorem PhyslibQuantumOptics.mean_tmsv' (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  HasSum (fun p => ↑p.2 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) (Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.numberProduct_tmsv`

`⟨n_a n_b⟩ = 2 sinh⁴ r + sinh² r`.

```lean
theorem PhyslibQuantumOptics.numberProduct_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
  HasSum (fun p => ↑p.1 * ↑p.2 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2)
    (2 * Real.sinh r ^ 4 + Real.sinh r ^ 2)
```

Hypotheses:

- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.g2_tmsv`

**`g⁽²⁾ = 2` in one arm of the squeezed vacuum** (`r ≠ 0`).

```lean
theorem PhyslibQuantumOptics.g2_tmsv {r : ℝ} (hr : r ≠ 0) (u : ℂ) (hu : ‖u‖ = 1) :
  (∑' (p : ℕ × ℕ), ↑p.1 * (↑p.1 - 1) * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) /
      (∑' (p : ℕ × ℕ), ↑p.1 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) ^ 2 =
    2
```

Hypotheses:

- `hr : r ≠ 0`
- `hu : ‖u‖ = 1`

### `PhyslibQuantumOptics.heraldProb_tmsv`

Herald probability of the state: a threshold detector of efficiency `η` on the second mode
clicks with probability `ηq/(1 - (1 - η)q)`, `q = tanh² r`.

```lean
theorem PhyslibQuantumOptics.heraldProb_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) {η : ℝ} (hη0 : 0 ≤ η)
  (hη1 : η ≤ 1) :
  HasSum
    (fun p =>
      PhyslibQuantumOptics.thresholdClick η p.2 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2)
    (η * Real.tanh r ^ 2 / (1 - (1 - η) * Real.tanh r ^ 2))
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `hη0 : 0 ≤ η`
- `hη1 : η ≤ 1`

### `PhyslibQuantumOptics.crossCorrelation_tmsv`

**Cross-correlation of the two arms**: `⟨n_a n_b⟩/(⟨n_a⟩⟨n_b⟩) = 2 + 1/μ`, `μ = sinh² r`.

```lean
theorem PhyslibQuantumOptics.crossCorrelation_tmsv {r : ℝ} (hr : r ≠ 0) (u : ℂ) (hu : ‖u‖ = 1) :
  (∑' (p : ℕ × ℕ), ↑p.1 * ↑p.2 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) /
      ((∑' (p : ℕ × ℕ), ↑p.1 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) *
        ∑' (p : ℕ × ℕ), ↑p.2 * ‖↑(PhyslibQuantumOptics.tmsv r u hu) p‖ ^ 2) =
    2 + 1 / Real.sinh r ^ 2
```

Hypotheses:

- `hr : r ≠ 0`
- `hu : ‖u‖ = 1`
