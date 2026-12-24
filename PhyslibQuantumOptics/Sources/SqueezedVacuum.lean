/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PairStatistics
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.PSeries

/-!
# The two-mode squeezed vacuum, from the squeezing Hamiltonian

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
-/

open scoped ComplexConjugate

namespace PhyslibQuantumOptics

/-! ## A. Two modes in the number basis -/

/-- Square-summable amplitudes of the number states `|m, n⟩` of two modes. -/
noncomputable abbrev TwoMode := lp (fun _ : ℕ × ℕ => ℂ) 2

/-- Annihilation operator of the first (signal) mode, on amplitudes: `a|m+1, n⟩ = √(m+1)|m, n⟩`. -/
noncomputable def lowerS (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (Real.sqrt (p.1 + 1) : ℂ) * c (p.1 + 1, p.2)

/-- Annihilation operator of the second (idler) mode, on amplitudes. -/
noncomputable def lowerI (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  (Real.sqrt (p.2 + 1) : ℂ) * c (p.1, p.2 + 1)

/-- Creation operator of the first mode, on amplitudes: `a†|m, n⟩ = √(m+1)|m+1, n⟩`. -/
noncomputable def raiseS (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (0, _) => 0
  | (m + 1, n) => (Real.sqrt (m + 1) : ℂ) * c (m, n)

/-- Creation operator of the second mode, on amplitudes. -/
noncomputable def raiseI (c : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (_, 0) => 0
  | (m, n + 1) => (Real.sqrt (n + 1) : ℂ) * c (m, n)

private lemma sqrt_mul_self_succ (n : ℕ) :
    (Real.sqrt (n + 1) : ℂ) * (Real.sqrt (n + 1) : ℂ) = n + 1 := by
  exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n + 1)

/-- `a a† - a† a = 1`. -/
theorem lowerS_raiseS (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
    lowerS (raiseS c) p - raiseS (lowerS c) p = c p := by
  obtain ⟨m, n⟩ := p
  cases m with
  | zero => simp [lowerS, raiseS]
  | succ m =>
    have h1 := sqrt_mul_self_succ m
    have h2 := sqrt_mul_self_succ (m + 1)
    simp only [lowerS, raiseS]
    push_cast at h2 ⊢
    linear_combination (c (m + 1, n)) * h2 - (c (m + 1, n)) * h1

/-- `b b† - b† b = 1`. -/
theorem lowerI_raiseI (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
    lowerI (raiseI c) p - raiseI (lowerI c) p = c p := by
  obtain ⟨m, n⟩ := p
  cases n with
  | zero => simp [lowerI, raiseI]
  | succ n =>
    have h1 := sqrt_mul_self_succ n
    have h2 := sqrt_mul_self_succ (n + 1)
    simp only [lowerI, raiseI]
    push_cast at h2 ⊢
    linear_combination (c (m, n + 1)) * h2 - (c (m, n + 1)) * h1

/-- The generator `-(i/ħ)H = κ (u a†b† - ū ab)` of the squeezing Hamiltonian, on amplitudes. -/
noncomputable def squeezeGen (κ : ℝ) (u : ℂ) (c : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  κ * (u * raiseS (raiseI c) p - conj u * lowerS (lowerI c) p)

/-- `ψ` solves `ψ' = κ (u a†b† - ū ab) ψ` in `ℓ²(ℕ × ℕ)`. -/
def IsSqueezeSolution (κ : ℝ) (u : ℂ) (ψ : ℝ → TwoMode) : Prop :=
  ∃ η : ℝ → TwoMode, ∀ t, HasDerivAt ψ (η t) t ∧ ∀ p, η t p = squeezeGen κ u (ψ t) p

/-- The vacuum `|0, 0⟩`. -/
noncomputable def vacuum : TwoMode := lp.single 2 (0, 0) 1

/-! ## B. The squeezed vacuum -/

/-- Amplitude `(u tanh r)ⁿ / cosh r` of `|n, n⟩`. -/
noncomputable def tmsvAmp (r : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  ((Real.tanh r ^ n / Real.cosh r : ℝ) : ℂ) * u ^ n

/-- The squeezing parameter `q = tanh² r`. -/
lemma tanh_sq_nonneg (r : ℝ) : 0 ≤ Real.tanh r ^ 2 := sq_nonneg _

lemma tanh_sq_eq (r : ℝ) : 1 - Real.tanh r ^ 2 = 1 / Real.cosh r ^ 2 := by
  have h := Real.cosh_sq r
  have hc := (Real.cosh_pos r).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

lemma tanh_sq_lt_one (r : ℝ) : Real.tanh r ^ 2 < 1 := by
  have := tanh_sq_eq r
  have hc : 0 < 1 / Real.cosh r ^ 2 := by have := Real.cosh_pos r; positivity
  linarith

lemma normSq_tmsvAmp (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖tmsvAmp r u n‖ ^ 2 = pairProb (Real.tanh r ^ 2) n := by
  have hc := (Real.cosh_pos r).ne'
  rw [tmsvAmp, norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, pairProb, tanh_sq_eq]
  field_simp
  ring

/-- The diagonal `n ↦ |n, n⟩`. -/
def diagIdx (n : ℕ) : ℕ × ℕ := (n, n)

lemma diagIdx_injective : Function.Injective diagIdx := fun a b h => by
  simpa [diagIdx] using h

lemma mem_range_diagIdx {p : ℕ × ℕ} : p ∈ Set.range diagIdx ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨n, rfl⟩; rfl
  · intro h; exact ⟨p.1, by ext <;> simp [diagIdx, h]⟩

/-- Sums over `|m, n⟩` of terms that vanish off the diagonal. -/
lemma hasSum_diag_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f : ℕ × ℕ → α} {s : α}
    (hf : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → f p = 0) :
    HasSum (fun n => f (n, n)) s ↔ HasSum f s :=
  diagIdx_injective.hasSum_iff fun p hp => hf p fun h => hp (mem_range_diagIdx.mpr h)

/-- Amplitudes of the two-mode squeezed vacuum. -/
noncomputable def tmsvFun (r : ℝ) (u : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then tmsvAmp r u p.2 else 0

lemma hasSum_norm_sq_tmsvFun (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun p => ‖tmsvFun r u p‖ ^ 2) 1 := by
  rw [← hasSum_diag_iff (fun p hp => by simp [tmsvFun, hp])]
  simpa [tmsvFun, normSq_tmsvAmp r hu] using
    hasSum_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)

lemma memℓp_tmsvFun (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) : Memℓp (tmsvFun r u) 2 := by
  refine memℓp_gen ?_
  simpa using (hasSum_norm_sq_tmsvFun r hu).summable

/-- **The two-mode squeezed vacuum** `(1/cosh r) ∑ₙ (u tanh r)ⁿ |n, n⟩`, `|u| = 1`. -/
noncomputable def tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) : TwoMode := ⟨tmsvFun r u, memℓp_tmsvFun r hu⟩

@[simp] lemma tmsv_apply (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (p : ℕ × ℕ) :
    tmsv r u hu p = tmsvFun r u p := rfl

lemma hasSum_norm_sq_twoMode (e : TwoMode) : HasSum (fun p => ‖e p‖ ^ 2) (‖e‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) e
  simpa using this

/-- The squeezed vacuum is normalised. -/
theorem norm_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) : ‖tmsv r u hu‖ = 1 := by
  have h := (hasSum_norm_sq_twoMode (tmsv r u hu)).unique (hasSum_norm_sq_tmsvFun r hu)
  nlinarith [norm_nonneg (tmsv r u hu)]

lemma tmsv_zero (u : ℂ) (hu : ‖u‖ = 1) : tmsv 0 u hu = vacuum := by
  ext p
  obtain ⟨m, n⟩ := p
  rw [tmsv_apply, vacuum, lp.single_apply, Pi.single_apply, tmsvFun, tmsvAmp]
  by_cases h : m = n
  · subst h
    cases m <;> simp
  · have : ¬ ((m, n) : ℕ × ℕ) = (0, 0) := by
      intro h'; rw [Prod.mk.injEq] at h'; exact h (h'.1.trans h'.2.symm)
    simp [h, this]

/-! ## C. It solves the Schrödinger equation -/

/-- Derivative of the amplitude of `|n, n⟩` with respect to `r`. -/
noncomputable def tmsvAmp' (r : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  (((n * Real.tanh r ^ (n - 1) - (n + 1) * Real.tanh r ^ (n + 1)) / Real.cosh r : ℝ) : ℂ) * u ^ n

lemma hasDerivAt_tanh' (r : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh r ^ 2) r := by
  have hc := (Real.cosh_pos r).ne'
  have h := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) hc
  have e : Real.tanh = Real.sinh / Real.cosh := by
    funext x; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine h.congr_deriv ?_
  rw [Pi.div_apply]
  field_simp

lemma hasDerivAt_tmsvAmp (r : ℝ) (u : ℂ) (n : ℕ) :
    HasDerivAt (fun s => tmsvAmp s u n) (tmsvAmp' r u n) r := by
  have hc := (Real.cosh_pos r).ne'
  have h := (((hasDerivAt_tanh' r).pow n).div (Real.hasDerivAt_cosh r) hc).ofReal_comp.mul_const
    (u ^ n)
  refine h.congr_deriv ?_
  have hs : Real.sinh r = Real.tanh r * Real.cosh r := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [tmsvAmp']
  congr 2
  rw [hs]
  have key : ∀ k : ℕ, (k : ℝ) * Real.tanh r ^ (k - 1) * Real.tanh r ^ 2 =
      k * Real.tanh r ^ (k + 1) := by
    intro k
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  simp only [Pi.pow_apply]
  field_simp
  linear_combination (-1 : ℝ) * key n

/-- `tmsvAmp'` is the squeezing generator applied to the state. -/
lemma tmsvAmp'_eq (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    tmsvAmp' r u n = squeezeGen 1 u (tmsvFun r u) (n, n) := by
  have huu : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]; norm_num
  have h2 := sqrt_mul_self_succ n
  cases n with
  | zero =>
    simp [tmsvAmp', squeezeGen, raiseS, lowerS, lowerI, tmsvFun, tmsvAmp]
    linear_combination (Complex.tanh r / Complex.cosh r) * huu
  | succ n =>
    have h1 := sqrt_mul_self_succ n
    simp only [tmsvAmp', squeezeGen, raiseS, raiseI, lowerS, lowerI, tmsvFun, tmsvAmp, ite_true,
      Nat.add_sub_cancel]
    push_cast at h2 ⊢
    set T : ℂ := Complex.tanh r
    set C : ℂ := Complex.cosh r
    linear_combination (-(u * u ^ n * T ^ n / C)) * h1 +
      (conj u * u ^ (n + 1 + 1) * T ^ (n + 1 + 1) / C) * h2 +
      ((n + 1 + 1) * u ^ (n + 1) * T ^ (n + 1 + 1) / C) * huu

lemma squeezeGen_tmsvFun_of_ne (κ r : ℝ) (u : ℂ) {p : ℕ × ℕ} (hp : p.1 ≠ p.2) :
    squeezeGen κ u (tmsvFun r u) p = 0 := by
  obtain ⟨m, n⟩ := p
  replace hp : m ≠ n := hp
  cases m <;> cases n <;>
    simp_all [squeezeGen, raiseS, raiseI, lowerS, lowerI, tmsvFun]

private lemma summable_succ_mul_geometric {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n := by
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add (summable_geometric_of_lt_one h0 h1)
  refine this.congr fun n => ?_
  ring

lemma abs_tanh_lt_of_abs_lt {r R : ℝ} (h : |r| < R) : |Real.tanh r| ≤ Real.tanh R := by
  have hm : StrictMono Real.tanh := by
    refine strictMono_of_deriv_pos fun x => ?_
    rw [(hasDerivAt_tanh' x).deriv]
    linarith [tanh_sq_lt_one x]
  rw [abs_lt] at h
  rw [abs_le, ← Real.tanh_neg]
  exact ⟨(hm h.1).le, (hm h.2).le⟩

lemma hasSum_single_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HasSum (fun n => (lp.single 2 (n, n) (tmsvAmp r u n) : TwoMode)) (tmsv r u hu) := by
  have h := lp.hasSum_single (p := 2) (by norm_num) (tmsv r u hu)
  rw [← hasSum_diag_iff (fun p hp => by simp [tmsvFun, hp])] at h
  simpa [tmsvFun] using h

/-- The derivative of the squeezed vacuum with respect to `r`, in the norm of `ℓ²`. -/
lemma hasDerivAt_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ η : TwoMode, HasDerivAt (fun s => tmsv s u hu) η r ∧
      ∀ p, η p = squeezeGen 1 u (tmsv r u hu) p := by
  set R := |r| + 1
  set ρ := Real.tanh R
  have hR : 0 < R := by positivity
  have hρ0 : 0 ≤ ρ := by
    have := abs_tanh_lt_of_abs_lt (r := 0) (R := R) (by simpa using hR)
    simpa using this
  have hρ1 : ρ < 1 := by
    have := tanh_sq_lt_one R
    nlinarith
  have hr : r ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have hS := summable_succ_mul_geometric hρ0 hρ1
  have hu1 : Summable fun n : ℕ => (n : ℝ) * ρ ^ (n - 1) + ((n : ℝ) + 1) * ρ ^ (n + 1) := by
    refine Summable.add ?_ ?_
    · rw [← summable_nat_add_iff 1]
      refine hS.congr fun n => ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    · refine (hS.mul_left ρ).congr fun n => ?_
      ring
  have hsing : ∀ (n : ℕ) (s : ℝ), HasDerivAt
      (fun s => (lp.single 2 (n, n) (tmsvAmp s u n) : TwoMode))
      (lp.single 2 (n, n) (tmsvAmp' s u n)) s := fun n s =>
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ × ℕ => ℂ) 2 (n, n)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s (hasDerivAt_tmsvAmp s u n)
  have hbd : ∀ (n : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) R →
      ‖(lp.single 2 (n, n) (tmsvAmp' s u n) : TwoMode)‖ ≤
        (n : ℝ) * ρ ^ (n - 1) + ((n : ℝ) + 1) * ρ ^ (n + 1) := by
    intro n s hs
    have hs' : |s| < R := by simpa using hs
    have ht := abs_tanh_lt_of_abs_lt hs'
    rw [lp.norm_single (by norm_num), tmsvAmp', norm_mul, norm_pow, hu, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos s)]
    refine (div_le_self (abs_nonneg _) (Real.one_le_cosh s)).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    gcongr
  have key := hasDerivAt_tsum_of_isPreconnected hu1 Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n s _ => hsing n s) hbd hr
    (hasSum_single_tmsv r u hu).summable hr
  have hfun : (fun s => ∑' n, (lp.single 2 (n, n) (tmsvAmp s u n) : TwoMode)) =
      fun s => tmsv s u hu := funext fun s => (hasSum_single_tmsv s u hu).tsum_eq
  rw [hfun] at key
  refine ⟨_, key, fun p => ?_⟩
  have hsum : HasSum (fun n => (lp.single 2 (n, n) (tmsvAmp' r u n) : TwoMode))
      (∑' n, (lp.single 2 (n, n) (tmsvAmp' r u n) : TwoMode)) :=
    (Summable.of_norm_bounded hu1 fun n => hbd n r hr).hasSum
  have hp := (lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 2 p).hasSum hsum
  have hp' : HasSum (fun n => (lp.single 2 (n, n) (tmsvAmp' r u n) : TwoMode) p)
      ((∑' n, (lp.single 2 (n, n) (tmsvAmp' r u n) : TwoMode)) p) := hp
  refine hp'.unique ?_
  by_cases h : p.1 = p.2
  · obtain ⟨m, n⟩ := p
    replace h : m = n := h
    subst h
    have := hasSum_ite_eq m (squeezeGen 1 u (tmsv r u hu) (m, m))
    convert this using 1
    funext n
    rw [lp.single_apply, Pi.single_apply]
    by_cases hn : n = m
    · subst hn; simp [tmsvAmp'_eq r hu]; rfl
    · have : ¬ ((m, m) : ℕ × ℕ) = (n, n) := by
        intro h'; rw [Prod.mk.injEq] at h'; exact hn h'.1.symm
      simp [hn, this]
  · have e : squeezeGen 1 u (tmsv r u hu) p = 0 := squeezeGen_tmsvFun_of_ne 1 r u h
    rw [e]
    convert hasSum_zero using 1
    funext n
    rw [lp.single_apply, Pi.single_apply, ite_eq_right]
    rintro rfl
    exact h rfl

/-- **The squeezed vacuum solves the Schrödinger equation** of the squeezing Hamiltonian. -/
theorem tmsv_isSqueezeSolution (κ : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    IsSqueezeSolution κ u fun t => tmsv (κ * t) u hu := by
  choose η hη using fun t : ℝ => hasDerivAt_tmsv (κ * t) u hu
  refine ⟨fun t => κ • η t, fun t => ⟨?_, fun p => ?_⟩⟩
  · have h1 : HasDerivAt (fun s : ℝ => κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    exact (hη t).1.scomp t h1
  · rw [lp.coeFn_smul, Pi.smul_apply, (hη t).2 p, squeezeGen, squeezeGen, Complex.real_smul]
    push_cast; ring

/-! ## D. Uniqueness -/

/-- If `|a N| ≤ N b N` with `b ≥ 0` summable, and `a` converges, its limit is `0`
(because `∑ 1/N = ∞`). -/
lemma limit_zero_of_le_mul_summable {a b : ℕ → ℝ} {L : ℝ} (hb : Summable b)
    (hab : ∀ N, |a N| ≤ N * b N) (ha : Filter.Tendsto a Filter.atTop (nhds L)) : L = 0 := by
  by_contra hL
  have hL' : 0 < |L| := abs_pos.mpr hL
  have h1 : ∀ᶠ N in Filter.atTop, |L| / 2 < |a N| :=
    ha.abs.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, ‖(1 : ℝ) / N‖ ≤ 2 / |L| * b N := by
    filter_upwards [h1, Filter.eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have := hab N
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hN']
    have h3 : |L| / 2 < N * b N := lt_of_lt_of_le hN this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hL']
    linarith
  exact Real.not_summable_one_div_natCast
    (Summable.of_norm_bounded_eventually_nat (hb.mul_left (2 / |L|)) h2)

/-- The box `{0, …, N-1}²` of number states. -/
def box (N : ℕ) : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N

lemma mem_box {N : ℕ} {p : ℕ × ℕ} : p ∈ box N ↔ p.1 < N ∧ p.2 < N := by simp [box]

lemma tendsto_box : Filter.Tendsto box Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_finset_of_monotone (fun M N h p hp => ?_) fun p => ?_
  · rw [mem_box] at hp ⊢; omega
  · exact ⟨p.1 + p.2 + 1, by rw [mem_box]; omega⟩

/-- Sum over the box of a function that vanishes on the axes. -/
lemma sum_box_succ {f : ℕ × ℕ → ℝ} (h1 : ∀ n, f (0, n) = 0) (h2 : ∀ m, f (m, 0) = 0) (N : ℕ) :
    ∑ p ∈ box (N + 1), f p = ∑ p ∈ box N, f (p.1 + 1, p.2 + 1) := by
  rw [box, box, Finset.sum_product, Finset.sum_product, Finset.sum_range_succ']
  simp only [h1, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_range_succ']
  simp [h2]

/-- **The squeezing Hamiltonian is symmetric on `ℓ²`**: `Re⟨e, g⟩ = 0` when `g ∈ ℓ²` is the
generator applied to `e ∈ ℓ²`. -/
theorem re_inner_squeezeGen (κ : ℝ) (u : ℂ) {e g : TwoMode}
    (hg : ∀ p, g p = squeezeGen κ u e p) : (inner ℂ e g).re = 0 := by
  -- `T p` is the pair-creation term into `p`.
  set T : ℕ × ℕ → ℝ := fun p => (conj (e p) * (u * raiseS (raiseI e) p)).re with hT
  set Q : ℕ × ℕ → ℝ := fun p => ‖u‖ * (‖e p‖ * ‖e (p.1 - 1, p.2 - 1)‖) *
    (if p.1 = 0 ∨ p.2 = 0 then 0 else 1) with hQ
  have T1 : ∀ n, T (0, n) = 0 := fun n => by simp [hT, raiseS]
  have T2 : ∀ m, T (m, 0) = 0 := fun m => by cases m <;> simp [hT, raiseS, raiseI]
  have Q1 : ∀ n, Q (0, n) = 0 := fun n => by simp [hQ]
  have Q2 : ∀ m, Q (m, 0) = 0 := fun m => by simp [hQ]
  have Q0 : ∀ p, 0 ≤ Q p := fun p => by simp only [hQ]; split_ifs <;> positivity
  have hterm : ∀ p : ℕ × ℕ, (inner ℂ (e p) (g p)).re = κ * (T p - T (p.1 + 1, p.2 + 1)) := by
    rintro ⟨m, n⟩
    simp only [hT, hg, squeezeGen, raiseS, raiseI, lowerS, lowerI, RCLike.inner_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsum : HasSum (fun p => κ * (T p - T (p.1 + 1, p.2 + 1))) (inner ℂ e g).re := by
    have := Complex.reCLM.hasSum (lp.hasSum_inner e g)
    exact (this.congr_fun fun p => (hterm p).symm)
  -- partial sums over boxes telescope
  have hpart : ∀ N, ∑ p ∈ box N, κ * (T p - T (p.1 + 1, p.2 + 1)) =
      -κ * (∑ p ∈ box (N + 1), T p - ∑ p ∈ box N, T p) := by
    intro N
    rw [sum_box_succ T1 T2, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  have hlim := hsum.comp tendsto_box
  have hsub : ∀ N, box N ⊆ box (N + 1) := fun N p hp => by rw [mem_box] at hp ⊢; omega
  -- the shell between consecutive boxes
  have hTQ : ∀ N, ∀ p ∈ box (N + 1), |T p| ≤ N * Q p := by
    rintro N ⟨m, n⟩ hp
    rw [mem_box] at hp
    cases m with
    | zero => rw [T1, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Q0 _)
    | succ m =>
      cases n with
      | zero => rw [T2, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Q0 _)
      | succ n =>
        have hm : (m : ℝ) + 1 ≤ N := by have := hp.1; exact_mod_cast (by simp at this; omega)
        have hn : (n : ℝ) + 1 ≤ N := by have := hp.2; exact_mod_cast (by simp at this; omega)
        have hr : Real.sqrt (m + 1) * Real.sqrt (n + 1) ≤ N := by
          have h1 : Real.sqrt (m + 1) ≤ Real.sqrt N := Real.sqrt_le_sqrt hm
          have h2 : Real.sqrt (n + 1) ≤ Real.sqrt N := Real.sqrt_le_sqrt hn
          calc _ ≤ Real.sqrt N * Real.sqrt N := by gcongr
            _ = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
        refine (Complex.abs_re_le_norm _).trans ?_
        simp only [hQ, raiseS, raiseI, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Nat.add_sub_cancel]
        norm_num
        calc _ = (Real.sqrt (m + 1) * Real.sqrt (n + 1)) *
              (‖u‖ * (‖e (m + 1, n + 1)‖ * ‖e (m, n)‖)) := by ring
          _ ≤ _ := by gcongr
  set b : ℕ → ℝ := fun N => ∑ p ∈ box (N + 1), Q p - ∑ p ∈ box N, Q p with hb
  have hbs : ∀ N, b N = ∑ p ∈ box (N + 1) \ box N, Q p := fun N => by
    simp only [hb]; rw [← Finset.sum_sdiff (hsub N)]; ring
  have hb0 : ∀ N, 0 ≤ b N := fun N => by rw [hbs]; exact Finset.sum_nonneg fun p _ => Q0 p
  have hsh : ∀ N, |-κ * (∑ p ∈ box (N + 1), T p - ∑ p ∈ box N, T p)| ≤ N * (|κ| * b N) := by
    intro N
    have : ∑ p ∈ box (N + 1), T p - ∑ p ∈ box N, T p = ∑ p ∈ box (N + 1) \ box N, T p := by
      rw [← Finset.sum_sdiff (hsub N)]; ring
    rw [this, abs_mul, abs_neg, hbs, Finset.mul_sum, Finset.mul_sum]
    calc _ ≤ |κ| * ∑ p ∈ box (N + 1) \ box N, |T p| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have := hTQ N p (Finset.sdiff_subset hp)
          calc |κ| * |T p| ≤ |κ| * (N * Q p) := by gcongr
            _ = _ := by ring
  -- `Q` is summable, so `b` is
  have hes := (hasSum_norm_sq_twoMode e).summable
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1) := fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2
  have hS : Summable fun p : ℕ × ℕ => ‖u‖ * (‖e (p.1 + 1, p.2 + 1)‖ ^ 2 + ‖e p‖ ^ 2) :=
    ((hes.comp_injective hinj).add hes).mul_left _
  have hQbd : ∀ N, ∑ p ∈ box N, Q p ≤
      ∑' p : ℕ × ℕ, ‖u‖ * (‖e (p.1 + 1, p.2 + 1)‖ ^ 2 + ‖e p‖ ^ 2) := by
    intro N
    calc ∑ p ∈ box N, Q p ≤ ∑ p ∈ box (N + 1), Q p :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub N) fun p _ _ => Q0 p
      _ = ∑ p ∈ box N, Q (p.1 + 1, p.2 + 1) := sum_box_succ Q1 Q2 N
      _ ≤ ∑ p ∈ box N, ‖u‖ * (‖e (p.1 + 1, p.2 + 1)‖ ^ 2 + ‖e p‖ ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          simp only [hQ, Nat.add_sub_cancel]
          norm_num
          gcongr
          nlinarith [sq_nonneg (‖e (p.1 + 1, p.2 + 1)‖ - ‖e p‖),
            sq_nonneg ‖e (p.1 + 1, p.2 + 1)‖, sq_nonneg ‖e p‖]
      _ ≤ _ := hS.sum_le_tsum _ fun p _ => by positivity
  have hbsum : Summable b := by
    refine summable_of_sum_range_le hb0 (c := ∑' p : ℕ × ℕ,
      ‖u‖ * (‖e (p.1 + 1, p.2 + 1)‖ ^ 2 + ‖e p‖ ^ 2)) fun N => ?_
    rw [hb, Finset.sum_range_sub (fun N => ∑ p ∈ box N, Q p)]
    have : ∑ p ∈ box 0, Q p = 0 := by simp [box]
    rw [this, sub_zero]
    exact hQbd N
  refine limit_zero_of_le_mul_summable (hbsum.mul_left |κ|) (a := fun N =>
    -κ * (∑ p ∈ box (N + 1), T p - ∑ p ∈ box N, T p)) hsh ?_
  exact hlim.congr fun N => hpart N

lemma squeezeGen_sub (κ : ℝ) (u : ℂ) (c d : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
    squeezeGen κ u (c - d) p = squeezeGen κ u c p - squeezeGen κ u d p := by
  obtain ⟨m, n⟩ := p
  cases m <;> cases n <;> simp [squeezeGen, raiseS, raiseI, lowerS, lowerI] <;> ring

/-- **Uniqueness.** Two solutions of the squeezing Schrödinger equation with the same initial
state agree at all times. -/
theorem IsSqueezeSolution.unique {κ : ℝ} {u : ℂ} {ψ χ : ℝ → TwoMode}
    (hψ : IsSqueezeSolution κ u ψ) (hχ : IsSqueezeSolution κ u χ) (h0 : ψ 0 = χ 0) (t : ℝ) :
    ψ t = χ t := by
  obtain ⟨η, hη⟩ := hψ
  obtain ⟨ζ, hζ⟩ := hχ
  have hd : ∀ s, HasDerivAt (fun s => ψ s - χ s) (η s - ζ s) s := fun s => (hη s).1.sub (hζ s).1
  have hsq : ∀ s, HasDerivAt (fun s => ‖ψ s - χ s‖ ^ 2) 0 s := by
    intro s
    have hz : (inner ℂ (ψ s - χ s) (η s - ζ s)).re = 0 := by
      refine re_inner_squeezeGen κ u fun p => ?_
      rw [lp.coeFn_sub, lp.coeFn_sub, squeezeGen_sub, Pi.sub_apply, (hη s).2, (hζ s).2]
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hd s).inner ℂ (hd s))
    convert h2 using 1
    · funext r
      simp only [Function.comp_apply, Complex.reCLM_apply]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ r - χ r)).symm
    · simp only [Complex.reCLM_apply, Complex.add_re]
      rw [← inner_conj_symm (η s - ζ s) (ψ s - χ s), Complex.conj_re, hz]; ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hsq s).differentiableAt)
    (fun s => (hsq s).deriv) t 0
  simp only [h0, sub_self, norm_zero] at hc
  have : ‖ψ t - χ t‖ = 0 := by
    have : ‖ψ t - χ t‖ ^ 2 = 0 := by simpa using hc
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **The pair source.** Every solution starting from the vacuum is the two-mode squeezed vacuum
with squeezing parameter `r = κt`. -/
theorem eq_tmsv_of_isSqueezeSolution {κ : ℝ} {u : ℂ} (hu : ‖u‖ = 1) {ψ : ℝ → TwoMode}
    (hψ : IsSqueezeSolution κ u ψ) (h0 : ψ 0 = vacuum) (t : ℝ) : ψ t = tmsv (κ * t) u hu :=
  hψ.unique (tmsv_isSqueezeSolution κ u hu) (by rw [h0, mul_zero, tmsv_zero]) t

/-! ## E. Pair statistics of the state -/

/-- **Born rule for the squeezed vacuum**: the two modes always hold equal numbers, and the pair
number has the thermal distribution `pairProb (tanh² r)` of `PairStatistics.lean`. -/
theorem normSq_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (m n : ℕ) :
    ‖tmsv r u hu (m, n)‖ ^ 2 = if m = n then pairProb (Real.tanh r ^ 2) n else 0 := by
  rw [tmsv_apply, tmsvFun]
  split_ifs with h
  · exact normSq_tmsvAmp r hu n
  · simp

/-- **The thermal pair statistics, derived.** For a source with the squeezing Hamiltonian that
starts in the vacuum, the probability of `m` signal and `n` idler quanta at time `t` is
`δₘₙ (1 - q) qⁿ` with `q = tanh²(κt)`. -/
theorem pairStatistics_of_squeezing {κ : ℝ} {u : ℂ} (hu : ‖u‖ = 1) {ψ : ℝ → TwoMode}
    (hψ : IsSqueezeSolution κ u ψ) (h0 : ψ 0 = vacuum) (t : ℝ) (m n : ℕ) :
    ‖ψ t (m, n)‖ ^ 2 = if m = n then pairProb (Real.tanh (κ * t) ^ 2) n else 0 := by
  rw [eq_tmsv_of_isSqueezeSolution hu hψ h0 t, normSq_tmsv]

/-- Averages over the state are averages over the pair number. -/
theorem hasSum_tmsv_iff (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (f : ℕ × ℕ → ℝ) (s : ℝ) :
    HasSum (fun p => f p * ‖tmsv r u hu p‖ ^ 2) s ↔
      HasSum (fun n => f (n, n) * pairProb (Real.tanh r ^ 2) n) s := by
  rw [← hasSum_diag_iff (fun p hp => by
    obtain ⟨m, n⟩ := p
    rw [normSq_tmsv, ite_eq_right hp, mul_zero])]
  simp only [normSq_tmsv, ite_true]

/-- One mode on its own is thermal: `∑ₙ P(m, n) = (1 - q) qᵐ`. -/
theorem hasSum_marginal_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (m : ℕ) :
    HasSum (fun n => ‖tmsv r u hu (m, n)‖ ^ 2) (pairProb (Real.tanh r ^ 2) m) := by
  simp only [normSq_tmsv]
  convert hasSum_ite_eq m (pairProb (Real.tanh r ^ 2) m) using 1
  funext n
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

lemma tanh_sq_div (r : ℝ) : Real.tanh r ^ 2 / (1 - Real.tanh r ^ 2) = Real.sinh r ^ 2 := by
  have hc := (Real.cosh_pos r).ne'
  rw [tanh_sq_eq, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Mean number in the first mode: `sinh² r`. -/
theorem mean_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HasSum (fun p : ℕ × ℕ => (p.1 : ℝ) * ‖tmsv r u hu p‖ ^ 2) (Real.sinh r ^ 2) := by
  rw [hasSum_tmsv_iff r u hu fun p => (p.1 : ℝ), ← tanh_sq_div]
  exact hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)

/-- Mean number in the second mode: `sinh² r`. -/
theorem mean_tmsv' (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HasSum (fun p : ℕ × ℕ => (p.2 : ℝ) * ‖tmsv r u hu p‖ ^ 2) (Real.sinh r ^ 2) := by
  rw [hasSum_tmsv_iff r u hu fun p => (p.2 : ℝ), ← tanh_sq_div]
  exact hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)

/-- `⟨n_a n_b⟩ = 2 sinh⁴ r + sinh² r`. -/
theorem numberProduct_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HasSum (fun p : ℕ × ℕ => (p.1 : ℝ) * p.2 * ‖tmsv r u hu p‖ ^ 2)
      (2 * Real.sinh r ^ 4 + Real.sinh r ^ 2) := by
  rw [hasSum_tmsv_iff r u hu fun p => (p.1 : ℝ) * p.2]
  have h := (hasSum_factorial_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)).add
    (hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r))
  rw [tanh_sq_div] at h
  convert h using 1
  · funext n; ring
  · ring

/-- **`g⁽²⁾ = 2` in one arm of the squeezed vacuum** (`r ≠ 0`). -/
theorem g2_tmsv {r : ℝ} (hr : r ≠ 0) (u : ℂ) (hu : ‖u‖ = 1) :
    (∑' p : ℕ × ℕ, (p.1 : ℝ) * ((p.1 : ℝ) - 1) * ‖tmsv r u hu p‖ ^ 2) /
      (∑' p : ℕ × ℕ, (p.1 : ℝ) * ‖tmsv r u hu p‖ ^ 2) ^ 2 = 2 := by
  have h := hasSum_factorial_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)
  rw [← hasSum_tmsv_iff r u hu fun p => (p.1 : ℝ) * ((p.1 : ℝ) - 1), tanh_sq_div] at h
  rw [h.tsum_eq, (mean_tmsv r u hu).tsum_eq]
  have : Real.sinh r ≠ 0 := by rwa [ne_eq, Real.sinh_eq_zero]
  field_simp

/-- Herald probability of the state: a threshold detector of efficiency `η` on the second mode
clicks with probability `ηq/(1 - (1 - η)q)`, `q = tanh² r`. -/
theorem heraldProb_tmsv (r : ℝ) (u : ℂ) (hu : ‖u‖ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasSum (fun p : ℕ × ℕ => thresholdClick η p.2 * ‖tmsv r u hu p‖ ^ 2)
      (η * Real.tanh r ^ 2 / (1 - (1 - η) * Real.tanh r ^ 2)) := by
  rw [hasSum_tmsv_iff r u hu fun p => thresholdClick η p.2]
  simpa only [mul_comm] using
    heraldProb_eq hη0 hη1 (tanh_sq_nonneg r) (tanh_sq_lt_one r)

/-- **Cross-correlation of the two arms**: `⟨n_a n_b⟩/(⟨n_a⟩⟨n_b⟩) = 2 + 1/μ`, `μ = sinh² r`. -/
theorem crossCorrelation_tmsv {r : ℝ} (hr : r ≠ 0) (u : ℂ) (hu : ‖u‖ = 1) :
    (∑' p : ℕ × ℕ, (p.1 : ℝ) * p.2 * ‖tmsv r u hu p‖ ^ 2) /
      ((∑' p : ℕ × ℕ, (p.1 : ℝ) * ‖tmsv r u hu p‖ ^ 2) *
        ∑' p : ℕ × ℕ, (p.2 : ℝ) * ‖tmsv r u hu p‖ ^ 2) = 2 + 1 / Real.sinh r ^ 2 := by
  rw [(numberProduct_tmsv r u hu).tsum_eq, (mean_tmsv r u hu).tsum_eq, (mean_tmsv' r u hu).tsum_eq]
  have : Real.sinh r ≠ 0 := by rwa [ne_eq, Real.sinh_eq_zero]
  field_simp

end PhyslibQuantumOptics
