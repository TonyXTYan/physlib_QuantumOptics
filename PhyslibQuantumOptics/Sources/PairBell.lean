/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.SqueezedVacuum
import PhyslibQuantumOptics.LinearOptics.BeamSplitter
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Bell correlations of a multi-pair source

## Overview

A source fills two pairs of modes, `(a₀, b₀)` and `(a₁, b₁)`, each with a two-mode squeezed vacuum
(for atoms: two back-to-back momentum pairs). Alice mixes her modes `a₀, a₁` on a beam splitter
`U`, Bob his modes `b₀, b₁` on `V`. Because the source sometimes makes more than one pair, the Bell
correlation is reduced. This file computes by how much, from the state.

## What is counted

The coincidence rate of Alice's output `i` and Bob's output `j` is the mean product of the two
atom (photon) numbers in one shot, `R i j = ⟨n_{a,i} n_{b,j}⟩ = ‖A_i B_j Ψ‖²`, where
`A_i = ∑ₖ U i k aₖ` and `B_j = ∑ₗ V j l bₗ` are the output annihilation operators (`outAmp`,
`coincRate`). The detectors count every quantum; `n` atoms against `m` atoms count as `nm`
coincidences. The correlation is normalised by the total coincidence rate:

  `E = (R₀₀ + R₁₁ - R₀₁ - R₁₀) / (R₀₀ + R₁₁ + R₀₁ + R₁₀)`.

## Results

* `coincRate_eq` : `R i j` for any splitters, any two gains and any pump phases.
* `bellCorr_eq` : for equal gains with `μ = sinh² r` quanta per mode,
  `E = (1 + μ)/(1 + 3μ) · E₁`, where `E₁` is the correlation of a single pair.
* `bragg`, `bellCorr_bragg` : for 50:50 splitters with phases `φ_A`, `φ_B` (Bragg pulses),
  `E = -(1 + μ)/(1 + 3μ) · cos(φ_A + φ_B - α)`.
* `visibility_eq_tanh`, `visibility_eq_crossCorrelation` : the factor is also `1/(1 + 2q)`,
  `q = tanh² r`, and `(g - 1)/(g + 1)` with `g = 2 + 1/μ` the cross-correlation
  `⟨n_a n_b⟩/(⟨n_a⟩⟨n_b⟩)` of one pair of modes (`crossCorrelation_tmsv`).
* `chsh_bragg` : at the best settings `S = 2√2 (1 + μ)/(1 + 3μ)`.
* `chsh_gt_two_iff`, `chsh_gt_two_iff_tanh`, `chsh_gt_two_iff_crossCorrelation` : `S > 2` iff
  `μ < (2√2 - 1)/7 ≈ 0.261`, iff `q < (√2 - 1)/2 ≈ 0.207`, iff `g > 3 + 2√2 ≈ 5.83`.
* `bellCorr_efficiency` : if both of Alice's detectors have efficiency `η_A` and both of Bob's
  `η_B`, the normalised correlation does not change.

## Hypotheses

Equal gain in the two pairs of modes (from `bellCorr_eq` on), no other modes, lossless splitters,
detectors that count every quantum and do not saturate. A detector of efficiency `η` is modelled by
`√η` on its annihilation operator, as in `DetectorEfficiency.lean`.

**Fair sampling.** `E` is normalised by the coincidences found, so `|S| ≤ 2` holds for local models
only if the total number detected on each side does not depend on that side's setting for any value
of the hidden variable (`Bell.abs_chsh_intensity_le_two` in `physlib_QuantumMechanics`). That
library also has the bound with every trial kept, and the proof that no other settings do better
than the ones used here (`Bell.exists_violation_iff`).
-/

open scoped ComplexConjugate

namespace PhyslibQuantumOptics

/-! ## A. The state and the output operators -/

/-- Occupation numbers of the four modes, `((m₀, n₀), (m₁, n₁))`: `mₖ` in `aₖ`, `nₖ` in `bₖ`. -/
abbrev FourIdx := (ℕ × ℕ) × (ℕ × ℕ)

/-- Two independent squeezed vacua, `|tmsv r₀ u₀⟩ ⊗ |tmsv r₁ u₁⟩`, as amplitudes. -/
noncomputable def twoPairState (r₀ r₁ : ℝ) (u₀ u₁ : ℂ) (x : FourIdx) : ℂ :=
  tmsvFun r₀ u₀ x.1 * tmsvFun r₁ u₁ x.2

/-- Annihilation operator `aₖ` of Alice's mode `k`, on four-mode amplitudes. -/
noncomputable def lowerA (k : Fin 2) (Ψ : FourIdx → ℂ) (x : FourIdx) : ℂ :=
  if k = 0 then lowerS (fun p => Ψ (p, x.2)) x.1 else lowerS (fun p => Ψ (x.1, p)) x.2

/-- Annihilation operator `bₗ` of Bob's mode `l`, on four-mode amplitudes. -/
noncomputable def lowerB (l : Fin 2) (Ψ : FourIdx → ℂ) (x : FourIdx) : ℂ :=
  if l = 0 then lowerI (fun p => Ψ (p, x.2)) x.1 else lowerI (fun p => Ψ (x.1, p)) x.2

/-- `A_i B_j Ψ` for the output operators `A_i = ∑ₖ U i k aₖ`, `B_j = ∑ₗ V j l bₗ`. -/
noncomputable def outAmp (U V : BeamSplitter) (Ψ : FourIdx → ℂ) (i j : Fin 2) (x : FourIdx) : ℂ :=
  ∑ k, ∑ l, U.e i k * V.e j l * lowerA k (lowerB l Ψ) x

/-- Coincidence rate `⟨n_{a,i} n_{b,j}⟩ = ‖A_i B_j Ψ‖²` of Alice's output `i` and Bob's `j`. -/
noncomputable def coincRate (U V : BeamSplitter) (Ψ : FourIdx → ℂ) (i j : Fin 2) : ℝ :=
  ∑' x, ‖outAmp U V Ψ i j x‖ ^ 2

/-- `ab` applied to one squeezed vacuum: `(n+1) c_{n+1}` on `|n, n⟩`. -/
noncomputable def pairLower (r : ℝ) (u : ℂ) : ℕ × ℕ → ℂ := lowerS (lowerI (tmsvFun r u))

lemma lowerA_lowerB_twoPairState (r₀ r₁ : ℝ) (u₀ u₁ : ℂ) (k l : Fin 2) (x : FourIdx) :
    lowerA k (lowerB l (twoPairState r₀ r₁ u₀ u₁)) x =
      if k = 0 then
        if l = 0 then pairLower r₀ u₀ x.1 * tmsvFun r₁ u₁ x.2
        else lowerS (tmsvFun r₀ u₀) x.1 * lowerI (tmsvFun r₁ u₁) x.2
      else
        if l = 0 then lowerI (tmsvFun r₀ u₀) x.1 * lowerS (tmsvFun r₁ u₁) x.2
        else tmsvFun r₀ u₀ x.1 * pairLower r₁ u₁ x.2 := by
  fin_cases k <;> fin_cases l <;>
    simp [lowerA, lowerB, twoPairState, pairLower, lowerS, lowerI] <;> ring

/-! ## B. Supports -/

lemma tmsvFun_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2) : tmsvFun r u p = 0 := by
  simp [tmsvFun, h]

lemma pairLower_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2) : pairLower r u p = 0 := by
  simp [pairLower, lowerS, lowerI, tmsvFun, h]

lemma lowerS_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 + 1 ≠ p.2) : lowerS (tmsvFun r u) p = 0 := by
  simp [lowerS, tmsvFun, h]

lemma lowerI_ne {r : ℝ} {u : ℂ} {p : ℕ × ℕ} (h : p.1 ≠ p.2 + 1) : lowerI (tmsvFun r u) p = 0 := by
  simp [lowerI, tmsvFun, h]

/-- The three kinds of term never overlap, so their squared moduli add. -/
lemma norm_sq_split (r₀ r₁ : ℝ) (u₀ u₁ x y z w : ℂ) (p q : ℕ × ℕ) :
    ‖x * (pairLower r₀ u₀ p * tmsvFun r₁ u₁ q) + z * (lowerS (tmsvFun r₀ u₀) p *
        lowerI (tmsvFun r₁ u₁) q) + (w * (lowerI (tmsvFun r₀ u₀) p * lowerS (tmsvFun r₁ u₁) q) +
        y * (tmsvFun r₀ u₀ p * pairLower r₁ u₁ q))‖ ^ 2 =
      ‖x * (pairLower r₀ u₀ p * tmsvFun r₁ u₁ q) + y * (tmsvFun r₀ u₀ p * pairLower r₁ u₁ q)‖ ^ 2 +
        ‖z‖ ^ 2 * (‖lowerS (tmsvFun r₀ u₀) p‖ ^ 2 * ‖lowerI (tmsvFun r₁ u₁) q‖ ^ 2) +
        ‖w‖ ^ 2 * (‖lowerI (tmsvFun r₀ u₀) p‖ ^ 2 * ‖lowerS (tmsvFun r₁ u₁) q‖ ^ 2) := by
  by_cases h1 : p.1 = p.2
  · rw [lowerS_ne (r := r₀) (by omega : p.1 + 1 ≠ p.2), lowerI_ne (r := r₀) (by omega)]
    simp
  · rw [tmsvFun_ne (r := r₀) h1, pairLower_ne (r := r₀) h1]
    by_cases h2 : p.1 + 1 = p.2
    · rw [lowerI_ne (r := r₀) (by omega)]
      simp [mul_pow]
    · rw [lowerS_ne (r := r₀) h2]
      simp [mul_pow]

/-! ## C. Moments of one squeezed vacuum -/

section Moments

variable (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1)
include hu

lemma hasSum_normSq_lowerS :
    HasSum (fun p => ‖lowerS (tmsvFun r u) p‖ ^ 2) (Real.sinh r ^ 2) := by
  have h := hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)
  rw [tanh_sq_div, ← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
  have hinj : Function.Injective fun m : ℕ => (m, m + 1) := fun a b h => by
    simpa using congrArg Prod.fst h
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext m
    simp only [Function.comp_apply, lowerS, tmsvFun, ite_true, norm_mul, mul_pow,
      normSq_tmsvAmp r hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    push_cast; ring
  · intro p hp
    rw [lowerS_ne, norm_zero, zero_pow two_ne_zero]
    intro h'
    exact hp ⟨p.1, Prod.ext rfl h'⟩

lemma hasSum_normSq_lowerI :
    HasSum (fun p => ‖lowerI (tmsvFun r u) p‖ ^ 2) (Real.sinh r ^ 2) := by
  have h := hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)
  rw [tanh_sq_div, ← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
  have hinj : Function.Injective fun m : ℕ => (m + 1, m) := fun a b h => by
    simpa using congrArg Prod.snd h
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext m
    simp only [Function.comp_apply, lowerI, tmsvFun, ite_true, norm_mul, mul_pow,
      normSq_tmsvAmp r hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    push_cast; ring
  · intro p hp
    rw [lowerI_ne, norm_zero, zero_pow two_ne_zero]
    intro h'
    exact hp ⟨p.2, Prod.ext h'.symm rfl⟩

omit hu in
lemma pairLower_diag (n : ℕ) : pairLower r u (n, n) = (n + 1) * tmsvAmp r u (n + 1) := by
  have h := Complex.ofReal_injective.eq_iff.mpr
    (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n + 1))
  push_cast at h
  simp only [pairLower, lowerS, lowerI, tmsvFun, ite_true]
  rw [← mul_assoc]
  exact congrArg (· * tmsvAmp r u (n + 1)) h

/-- `‖ab ψ‖² = ⟨n_a n_b⟩ = 2μ² + μ`. -/
lemma hasSum_normSq_pairLower :
    HasSum (fun p => ‖pairLower r u p‖ ^ 2) (2 * Real.sinh r ^ 4 + Real.sinh r ^ 2) := by
  rw [← hasSum_diag_iff (fun p hp => by rw [pairLower_ne hp]; simp)]
  have h := (hasSum_factorial_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r)).add
    (hasSum_mean_pairProb (tanh_sq_nonneg r) (tanh_sq_lt_one r))
  rw [tanh_sq_div, ← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, add_zero] at h
  convert h using 1
  · funext n
    rw [pairLower_diag, norm_mul, mul_pow, normSq_tmsvAmp r hu]
    have : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      exact_mod_cast Complex.norm_natCast (n + 1)
    rw [this]; push_cast; ring
  · ring

/-- The pair amplitude `⟨ψ| ab |ψ⟩ = u sinh r cosh r`. -/
lemma hasSum_pairAmplitude :
    HasSum (fun p => conj (tmsvFun r u p) * pairLower r u p)
      (u * ((Real.sinh r * Real.cosh r : ℝ) : ℂ)) := by
  rw [← hasSum_diag_iff (fun p hp => by rw [pairLower_ne hp, mul_zero])]
  have h := heralded_mean (tanh_sq_nonneg r) (tanh_sq_lt_one r)
  have h' := (Complex.hasSum_ofReal.mpr h).mul_left (u * ((Real.tanh r : ℝ) : ℂ))
  convert h' using 1
  · funext n
    have e : tmsvAmp r u (n + 1) = u * ((Real.tanh r : ℝ) : ℂ) * tmsvAmp r u n := by
      simp only [tmsvAmp]; push_cast; ring
    have k : conj (tmsvAmp r u n) * tmsvAmp r u n = ((pairProb (Real.tanh r ^ 2) n : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← normSq_tmsvAmp r hu]; push_cast; rfl
    rw [pairLower_diag, e]
    simp only [tmsvFun, ite_true]
    push_cast at k ⊢
    linear_combination (u * Complex.tanh r * (n + 1)) * k
  · have hc := (Real.cosh_pos r).ne'
    have : Real.sinh r * Real.cosh r = Real.tanh r * (1 / (1 - Real.tanh r ^ 2)) := by
      rw [tanh_sq_eq, Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [this]; push_cast; ring

end Moments

/-! ## D. The coincidence rate -/

/-- Products of sums over the two pairs of modes. -/
lemma hasSum_mul_mul {f g : ℕ × ℕ → ℝ} {s t : ℝ} (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hs : HasSum f s) (ht : HasSum g t) : HasSum (fun p : FourIdx => f p.1 * g p.2) (s * t) :=
  hs.mul ht (hs.summable.mul_of_nonneg ht.summable hf hg)

lemma hasSum_re_mul_mul {f g : ℕ × ℕ → ℂ} {s t : ℂ} (z : ℂ) (hs : HasSum f s) (ht : HasSum g t) :
    HasSum (fun p : FourIdx => (z * (f p.1 * g p.2)).re) (z * (s * t)).re :=
  Complex.hasSum_re ((hs.mul ht (summable_mul_of_summable_norm (summable_norm_iff.mpr hs.summable)
    (summable_norm_iff.mpr ht.summable))).mul_left z)

/-- The interference term of the two ways to lose one pair. -/
lemma hasSum_crossTerm (r₀ r₁ : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (z : ℂ) :
    HasSum (fun p : FourIdx => (z * ((conj (pairLower r₀ u₀ p.1) * tmsvFun r₀ u₀ p.1) *
        (conj (tmsvFun r₁ u₁ p.2) * pairLower r₁ u₁ p.2))).re)
      ((z * (conj u₀ * u₁)).re *
        (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁))) := by
  have c0 := hasSum_pairAmplitude r₀ h0
  have c1 := hasSum_pairAmplitude r₁ h1
  have c0' : HasSum (fun p => conj (pairLower r₀ u₀ p) * tmsvFun r₀ u₀ p)
      (conj (u₀ * ((Real.sinh r₀ * Real.cosh r₀ : ℝ) : ℂ))) := by
    refine (Complex.hasSum_conj'.mpr c0).congr_fun fun p => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have a3 := hasSum_re_mul_mul z c0' c1
  have e : z * (conj (u₀ * ((Real.sinh r₀ * Real.cosh r₀ : ℝ) : ℂ)) *
      (u₁ * ((Real.sinh r₁ * Real.cosh r₁ : ℝ) : ℂ))) =
      ((Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁) : ℝ) : ℂ) *
        (z * (conj u₀ * u₁)) := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul (Real.sinh r₀ * Real.cosh r₀)]; ring
  rw [e, Complex.re_ofReal_mul] at a3
  rw [mul_comm (z * (conj u₀ * u₁)).re]
  exact a3

/-- `|xa + yb|² = |x|²|a|² + |y|²|b|² + 2 Re(conj x y · conj a b)`. -/
lemma norm_sq_two_terms (x y a b : ℂ) : ‖x * a + y * b‖ ^ 2 =
    ‖x‖ ^ 2 * ‖a‖ ^ 2 + ‖y‖ ^ 2 * ‖b‖ ^ 2 + 2 * (conj x * y * (conj a * b)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, norm_mul, mul_pow, mul_pow]
  congr 2
  rw [← Complex.conj_re]
  congr 1
  simp only [map_mul, Complex.conj_conj]; ring

/-- Sum over the four modes of the interference of the two ways to lose one pair. -/
lemma hasSum_pairTerm (r₀ r₁ : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (x y : ℂ) :
    HasSum (fun p : FourIdx => ‖x * (pairLower r₀ u₀ p.1 * tmsvFun r₁ u₁ p.2) +
        y * (tmsvFun r₀ u₀ p.1 * pairLower r₁ u₁ p.2)‖ ^ 2)
      (‖x‖ ^ 2 * (2 * Real.sinh r₀ ^ 4 + Real.sinh r₀ ^ 2) +
        ‖y‖ ^ 2 * (2 * Real.sinh r₁ ^ 4 + Real.sinh r₁ ^ 2) +
        2 * (conj (x * u₀) * (y * u₁)).re *
          (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁))) := by
  have a1 := hasSum_mul_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hasSum_normSq_pairLower r₀ h0) (hasSum_norm_sq_tmsvFun r₁ h1)
  have a2 := hasSum_mul_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hasSum_norm_sq_tmsvFun r₀ h0) (hasSum_normSq_pairLower r₁ h1)
  have a3 := hasSum_crossTerm r₀ r₁ h0 h1 (conj x * y)
  have key := ((a1.mul_left (‖x‖ ^ 2)).add (a2.mul_left (‖y‖ ^ 2))).add (a3.mul_left 2)
  have e : (conj (x * u₀) * (y * u₁)).re = (conj x * y * (conj u₀ * u₁)).re := by
    rw [map_mul]; congr 1; ring
  rw [mul_one, one_mul, ← mul_assoc 2, ← e] at key
  refine key.congr_fun fun p => ?_
  rw [norm_sq_two_terms, norm_mul, norm_mul, mul_pow, mul_pow, map_mul]
  congr 3
  ring

/-- **The coincidence rate** `⟨n_{a,i} n_{b,j}⟩` for two squeezed vacua with gains `r₀, r₁` and
pump phases `u₀, u₁`, and any beam splitters. -/
theorem coincRate_eq (U V : BeamSplitter) (r₀ r₁ : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1)
    (i j : Fin 2) :
    HasSum (fun x => ‖outAmp U V (twoPairState r₀ r₁ u₀ u₁) i j x‖ ^ 2)
      (‖U.e i 0 * V.e j 0‖ ^ 2 * (2 * Real.sinh r₀ ^ 4 + Real.sinh r₀ ^ 2) +
        ‖U.e i 1 * V.e j 1‖ ^ 2 * (2 * Real.sinh r₁ ^ 4 + Real.sinh r₁ ^ 2) +
        2 * (conj (U.e i 0 * V.e j 0 * u₀) * (U.e i 1 * V.e j 1 * u₁)).re *
          (Real.sinh r₀ * Real.cosh r₀ * (Real.sinh r₁ * Real.cosh r₁)) +
        ‖U.e i 0 * V.e j 1‖ ^ 2 * (Real.sinh r₀ ^ 2 * Real.sinh r₁ ^ 2) +
        ‖U.e i 1 * V.e j 0‖ ^ 2 * (Real.sinh r₀ ^ 2 * Real.sinh r₁ ^ 2)) := by
  have b1 := hasSum_mul_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hasSum_normSq_lowerS r₀ h0) (hasSum_normSq_lowerI r₁ h1)
  have b2 := hasSum_mul_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (hasSum_normSq_lowerI r₀ h0) (hasSum_normSq_lowerS r₁ h1)
  have key := ((hasSum_pairTerm r₀ r₁ h0 h1 (U.e i 0 * V.e j 0) (U.e i 1 * V.e j 1)).add
    (b1.mul_left (‖U.e i 0 * V.e j 1‖ ^ 2))).add (b2.mul_left (‖U.e i 1 * V.e j 0‖ ^ 2))
  refine key.congr_fun fun p => ?_
  rw [← norm_sq_split, outAmp]
  simp only [Fin.sum_univ_two, lowerA_lowerB_twoPairState]
  simp

/-! ## E. The Bell correlation -/

/-- The normalised correlation `(R₀₀ + R₁₁ - R₀₁ - R₁₀)/(R₀₀ + R₁₁ + R₀₁ + R₁₀)`. -/
noncomputable def normCorr (R : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (R 0 0 + R 1 1 - R 0 1 - R 1 0) / (R 0 0 + R 1 1 + R 0 1 + R 1 0)

/-- Outcome probability of a single pair `(u₀|0⟩|0⟩ + u₁|1⟩|1⟩)/√2` behind the splitters. -/
noncomputable def singlePairProb (U V : BeamSplitter) (u₀ u₁ : ℂ) (i j : Fin 2) : ℝ :=
  ‖U.e i 0 * V.e j 0 * u₀ + U.e i 1 * V.e j 1 * u₁‖ ^ 2 / 2

/-- Correlation of the double-squeezed state behind two splitters. -/
noncomputable def bellCorr (U V : BeamSplitter) (r : ℝ) (u₀ u₁ : ℂ) : ℝ :=
  normCorr (coincRate U V (twoPairState r r u₀ u₁))

/-- The reduction of the fringe by extra pairs, `(1 + μ)/(1 + 3μ)`. -/
noncomputable def pairVisibility (μ : ℝ) : ℝ := (1 + μ) / (1 + 3 * μ)

lemma e_sq_sum (U : BeamSplitter) (i : Fin 2) : ‖U.e i 0‖ ^ 2 + ‖U.e i 1‖ ^ 2 = 1 := by
  simp only [← Complex.normSq_eq_norm_sq]
  fin_cases i
  · exact U.normSq_row0
  · exact U.normSq_row1

/-- With equal gains, `R i j = μ² + 2μ(1 + μ) P₁(i, j)`: an uncorrelated floor from different pairs
plus the single-pair signal. -/
theorem coincRate_equal_gain (U V : BeamSplitter) (r : ℝ) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1)
    (h1 : ‖u₁‖ = 1) (i j : Fin 2) :
    coincRate U V (twoPairState r r u₀ u₁) i j =
      (Real.sinh r ^ 2) ^ 2 +
        2 * Real.sinh r ^ 2 * (1 + Real.sinh r ^ 2) * singlePairProb U V u₀ u₁ i j := by
  rw [coincRate, (coincRate_eq U V r r h0 h1 i j).tsum_eq, singlePairProb]
  have hU := e_sq_sum U i
  have hV := e_sq_sum V j
  have hc : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by rw [Real.cosh_sq]; ring
  have hx : ‖U.e i 0 * V.e j 0 * u₀ + U.e i 1 * V.e j 1 * u₁‖ ^ 2 =
      ‖U.e i 0 * V.e j 0‖ ^ 2 + ‖U.e i 1 * V.e j 1‖ ^ 2 +
        2 * (conj (U.e i 0 * V.e j 0 * u₀) * (U.e i 1 * V.e j 1 * u₁)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul _ u₀, norm_mul _ u₁, h0, h1, mul_one, mul_one,
      ← Complex.conj_re (_ * conj _), map_mul, Complex.conj_conj]
  rw [hx]
  simp only [norm_mul, mul_pow]
  set A := ‖U.e i 0‖ ^ 2
  set B := ‖U.e i 1‖ ^ 2
  set C := ‖V.e j 0‖ ^ 2
  set D := ‖V.e j 1‖ ^ 2
  set X := (conj (U.e i 0 * V.e j 0 * u₀) * (U.e i 1 * V.e j 1 * u₁)).re
  have hABCD : A * C + B * D + A * D + B * C = 1 := by
    linear_combination (C + D) * hU + hV
  linear_combination (Real.sinh r ^ 4) * hABCD + (2 * X * Real.sinh r ^ 2) * hc

lemma sum_singlePairProb (U V : BeamSplitter) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) :
    singlePairProb U V u₀ u₁ 0 0 + singlePairProb U V u₀ u₁ 1 1 + singlePairProb U V u₀ u₁ 0 1 +
      singlePairProb U V u₀ u₁ 1 0 = 1 := by
  have hU0 := U.normSq_col0
  have hV0 := V.normSq_col0
  have hU1 : Complex.normSq (U.e 0 1) + Complex.normSq (U.e 1 1) = 1 := by
    rw [U.normSq_e01, U.normSq_e11, U.R_add_T]
  have hV1 : Complex.normSq (V.e 0 1) + Complex.normSq (V.e 1 1) = 1 := by
    rw [V.normSq_e01, V.normSq_e11, V.R_add_T]
  have hx := U.col_orth
  have nu0 : Complex.normSq u₀ = 1 := by rw [Complex.normSq_eq_norm_sq, h0, one_pow]
  have nu1 : Complex.normSq u₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  have cr : ∀ j, (U.e 0 0 * V.e j 0 * u₀ * conj (U.e 0 1 * V.e j 1 * u₁)).re +
      (U.e 1 0 * V.e j 0 * u₀ * conj (U.e 1 1 * V.e j 1 * u₁)).re = 0 := by
    intro j
    have hx' : U.e 0 0 * conj (U.e 0 1) + U.e 1 0 * conj (U.e 1 1) = 0 := by
      have := congrArg conj hx
      simpa using this
    rw [← Complex.add_re]
    have : U.e 0 0 * V.e j 0 * u₀ * conj (U.e 0 1 * V.e j 1 * u₁) +
        U.e 1 0 * V.e j 0 * u₀ * conj (U.e 1 1 * V.e j 1 * u₁) = 0 := by
      simp only [map_mul]
      linear_combination (V.e j 0 * u₀ * conj (V.e j 1) * conj u₁) * hx'
    rw [this, Complex.zero_re]
  have c0 := cr 0
  have c1 := cr 1
  simp only [singlePairProb, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  simp only [Complex.normSq_mul, nu0, nu1, mul_one] at *
  linear_combination c0 + c1 +
    (Complex.normSq (V.e 0 0) + Complex.normSq (V.e 1 0)) / 2 * hU0 + hV0 / 2 +
    (Complex.normSq (V.e 0 1) + Complex.normSq (V.e 1 1)) / 2 * hU1 + hV1 / 2

/-- **Extra pairs lower the Bell correlation by `(1 + μ)/(1 + 3μ)`**, `μ = sinh² r` the mean number
per mode, for any two lossless splitters. -/
theorem bellCorr_eq (U V : BeamSplitter) {r : ℝ} (hr : r ≠ 0) {u₀ u₁ : ℂ} (h0 : ‖u₀‖ = 1)
    (h1 : ‖u₁‖ = 1) :
    bellCorr U V r u₀ u₁ =
      pairVisibility (Real.sinh r ^ 2) * normCorr (singlePairProb U V u₀ u₁) := by
  have hs := sum_singlePairProb U V h0 h1
  have hμ : 0 < Real.sinh r ^ 2 := by
    have : Real.sinh r ≠ 0 := by rwa [ne_eq, Real.sinh_eq_zero]
    positivity
  simp only [bellCorr, normCorr, coincRate_equal_gain U V r h0 h1, hs, div_one, pairVisibility]
  set μ := Real.sinh r ^ 2
  set P := singlePairProb U V u₀ u₁
  have hden : μ ^ 2 + 2 * μ * (1 + μ) * P 0 0 + (μ ^ 2 + 2 * μ * (1 + μ) * P 1 1) +
      (μ ^ 2 + 2 * μ * (1 + μ) * P 0 1) + (μ ^ 2 + 2 * μ * (1 + μ) * P 1 0) =
      2 * μ * (1 + 3 * μ) := by linear_combination (2 * μ * (1 + μ)) * hs
  rw [hden]
  field_simp
  ring

/-! ## F. Bragg splitters and the CHSH value -/

/-- The phase factor `e^{iφ}`. -/
noncomputable def cis (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)

lemma norm_cis (φ : ℝ) : ‖cis φ‖ = 1 := by rw [cis, Complex.norm_exp_ofReal_mul_I]

lemma cis_mul (φ θ : ℝ) : cis φ * cis θ = cis (φ + θ) := by
  simp [cis, add_mul, Complex.exp_add]

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma conj_cis (φ : ℝ) : conj (cis φ) = cis (-φ) := by simp [cis, ← Complex.exp_conj]

lemma cis_re (φ : ℝ) : (cis φ).re = Real.cos φ := by rw [cis, Complex.exp_ofReal_mul_I_re]

private lemma half_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- **The Bragg splitter** with laser phase `φ`: `(1/√2) [[1, -i e^{-iφ}], [-i e^{iφ}, 1]]`. It is
the resonant `π/2` pulse solved in `physlib_QuantumMechanics` (`Bragg.pulse_half`). -/
noncomputable def bragg (φ : ℝ) : BeamSplitter :=
  ⟨⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![1, -(Complex.I * cis (-φ)); -(Complex.I * cis φ), 1], by
    have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, half_sq]; norm_num
    have hp : cis φ * cis (-φ) = 1 := by rw [cis_mul, add_neg_cancel, cis_zero]
    have cs : conj ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.star_apply, RCLike.star_def, map_mul,
        map_neg, map_one, cs, Complex.conj_I, conj_cis, neg_neg, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] <;>
      generalize ((Real.sqrt 2 / 2 : ℝ) : ℂ) = s at hs ⊢
    · linear_combination 2 * hs + s * s * hp - s * s * cis φ * cis (-φ) * Complex.I_sq
    · ring
    · ring
    · linear_combination 2 * hs + s * s * hp - s * s * cis φ * cis (-φ) * Complex.I_sq⟩⟩

lemma bragg_e (φ : ℝ) (i k : Fin 2) :
    (bragg φ).e i k = ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      (if i = k then 1 else if i = 0 then -(Complex.I * cis (-φ)) else -(Complex.I * cis φ)) := by
  fin_cases i <;> fin_cases k <;> simp [bragg, BeamSplitter.e]

lemma norm_sq_one_sub_cis (θ : ℝ) : ‖1 - cis θ‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq (cis θ), norm_cis]
  simp [conj_cis, cis_re]
  ring

lemma norm_sq_one_add_cis (θ : ℝ) : ‖1 + cis θ‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq (cis θ), norm_cis]
  simp [conj_cis, cis_re]
  ring

/-- Outcome probabilities of a single pair behind Bragg splitters. -/
theorem singlePairProb_bragg (φA φB α : ℝ) (i j : Fin 2) :
    singlePairProb (bragg φA) (bragg φB) 1 (cis α) i j =
      (1 - (if i = j then 1 else -1) * Real.cos (φA + φB - α)) / 4 := by
  have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, half_sq]; norm_num
  have pa : cis φA * cis (-φA) = 1 := by rw [cis_mul, add_neg_cancel, cis_zero]
  have pb : cis φB * cis (-φB) = 1 := by rw [cis_mul, add_neg_cancel, cis_zero]
  have p1 : cis (-(φA + φB - α)) = cis α * cis (-φA) * cis (-φB) := by
    rw [cis_mul, cis_mul]; congr 1; ring
  have c1 := norm_sq_one_sub_cis (-(φA + φB - α))
  have c2 := norm_sq_one_add_cis (-(φA + φB - α))
  rw [Real.cos_neg] at c1 c2
  have nI : ∀ θ, ‖(1 / 2 : ℂ) * (-(Complex.I * cis θ))‖ = 1 / 2 := fun θ => by
    rw [norm_mul, norm_neg, norm_mul, norm_cis, Complex.norm_I]; norm_num
  have nP : ‖(1 / 2 : ℂ) * (-(cis φA * cis φB))‖ = 1 / 2 := by
    rw [norm_mul, norm_neg, norm_mul, norm_cis, norm_cis]; norm_num
  have n0 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [singlePairProb]
  simp only [bragg_e, mul_one]
  generalize ((Real.sqrt 2 / 2 : ℝ) : ℂ) = s at hs ⊢
  fin_cases i <;> fin_cases j
  · have e : s * 1 * (s * 1) + s * -(Complex.I * cis (-φA)) * (s * -(Complex.I * cis (-φB))) *
        cis α = 1 / 2 * (1 - cis (-(φA + φB - α))) := by
      rw [p1]
      linear_combination (1 - cis α * cis (-φA) * cis (-φB)) * hs +
        (s * s * cis α * cis (-φA) * cis (-φB)) * Complex.I_sq
    simp only [Fin.zero_eta, Fin.isValue, ite_true, zero_ne_one, ite_false, e, norm_mul,
      mul_pow, c1, n0]
    ring
  · have e : s * 1 * (s * -(Complex.I * cis φB)) + s * -(Complex.I * cis (-φA)) * (s * 1) *
        cis α = 1 / 2 * (-(Complex.I * cis φB)) * (1 + cis (-(φA + φB - α))) := by
      rw [p1]
      linear_combination (-(Complex.I * (cis φB + cis α * cis (-φA)))) * hs +
        (1 / 2 * Complex.I * cis α * cis (-φA)) * pb
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false,
      e]
    rw [norm_mul, mul_pow, nI, c2]
    ring
  · have e : s * -(Complex.I * cis φA) * (s * 1) + s * 1 * (s * -(Complex.I * cis (-φB))) *
        cis α = 1 / 2 * (-(Complex.I * cis φA)) * (1 + cis (-(φA + φB - α))) := by
      rw [p1]
      linear_combination (-(Complex.I * (cis φA + cis α * cis (-φB)))) * hs +
        (1 / 2 * Complex.I * cis α * cis (-φB)) * pa
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false,
      e]
    rw [norm_mul, mul_pow, nI, c2]
    ring
  · have e : s * -(Complex.I * cis φA) * (s * -(Complex.I * cis φB)) + s * 1 * (s * 1) *
        cis α = 1 / 2 * (-(cis φA * cis φB)) * (1 - cis (-(φA + φB - α))) := by
      rw [p1]
      linear_combination (cis α - cis φA * cis φB) * hs +
        (s * s * cis φA * cis φB) * Complex.I_sq -
        (1 / 2 * cis α * (cis φB * cis (-φB))) * pa - (1 / 2 * cis α) * pb
    simp only [Fin.mk_one, Fin.isValue, ite_true, one_ne_zero, ite_false, e]
    rw [norm_mul, mul_pow, nP, c1]
    ring

/-- A single pair behind Bragg splitters: `E₁ = -cos(φ_A + φ_B - α)`. -/
theorem normCorr_singlePair_bragg (φA φB α : ℝ) :
    normCorr (singlePairProb (bragg φA) (bragg φB) 1 (cis α)) = -Real.cos (φA + φB - α) := by
  simp only [normCorr, singlePairProb_bragg]
  norm_num
  ring

/-- **The Bell correlation of a multi-pair source with Bragg splitters**:
`E(φ_A, φ_B) = -(1 + μ)/(1 + 3μ) · cos(φ_A + φ_B - α)`, `μ = sinh² r`. -/
theorem bellCorr_bragg {r : ℝ} (hr : r ≠ 0) (φA φB α : ℝ) :
    bellCorr (bragg φA) (bragg φB) r 1 (cis α) =
      pairVisibility (Real.sinh r ^ 2) * -Real.cos (φA + φB - α) := by
  rw [bellCorr_eq _ _ hr norm_one (norm_cis α), normCorr_singlePair_bragg]

/-- `(1 + μ)/(1 + 3μ) = 1/(1 + 2q)` with `q = tanh² r` (fraction of pair events with more than one
pair, `multiPairFraction`). -/
theorem visibility_eq_tanh (r : ℝ) :
    pairVisibility (Real.sinh r ^ 2) = 1 / (1 + 2 * Real.tanh r ^ 2) := by
  have h := Real.cosh_sq r
  have hc := (Real.cosh_pos r).ne'
  have h1 : (0 : ℝ) < 1 + 3 * Real.sinh r ^ 2 := by positivity
  have h2 : (0 : ℝ) < Real.cosh r ^ 2 + 2 * Real.sinh r ^ 2 := by positivity
  rw [pairVisibility, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [h]; ring

/-- `(1 + μ)/(1 + 3μ) = (g - 1)/(g + 1)` with `g = 2 + 1/μ` the cross-correlation of one pair of
modes. -/
theorem visibility_eq_crossCorrelation {μ : ℝ} (hμ : 0 < μ) :
    pairVisibility μ = ((2 + 1 / μ) - 1) / ((2 + 1 / μ) + 1) := by
  have : (0 : ℝ) < 1 + 3 * μ := by positivity
  rw [pairVisibility]
  field_simp
  ring

/-- **CHSH value of the multi-pair source** at Alice's phases `α, α + π/2` and Bob's
`3π/4, 5π/4`: `S = 2√2 (1 + μ)/(1 + 3μ)`. -/
theorem chsh_bragg {r : ℝ} (hr : r ≠ 0) (α : ℝ) :
    bellCorr (bragg α) (bragg (3 * Real.pi / 4)) r 1 (cis α) +
      bellCorr (bragg α) (bragg (5 * Real.pi / 4)) r 1 (cis α) +
      bellCorr (bragg (α + Real.pi / 2)) (bragg (3 * Real.pi / 4)) r 1 (cis α) -
      bellCorr (bragg (α + Real.pi / 2)) (bragg (5 * Real.pi / 4)) r 1 (cis α) =
      2 * Real.sqrt 2 * pairVisibility (Real.sinh r ^ 2) := by
  simp only [bellCorr_bragg hr]
  have h1 : Real.cos (α + 3 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]; congr 1; ring
  have h2 : Real.cos (α + 5 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h3 : Real.cos (α + Real.pi / 2 + 3 * Real.pi / 4 - α) = -(Real.sqrt 2 / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_add_pi]; congr 1; ring
  have h4 : Real.cos (α + Real.pi / 2 + 5 * Real.pi / 4 - α) = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, ← Real.cos_two_pi_sub]; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- **How many extra pairs a CHSH violation allows**: `S > 2` iff the mean number per mode is below
`(2√2 - 1)/7 ≈ 0.261`. -/
theorem chsh_gt_two_iff {μ : ℝ} (hμ : 0 ≤ μ) :
    2 < 2 * Real.sqrt 2 * pairVisibility μ ↔ μ < (2 * Real.sqrt 2 - 1) / 7 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
  have hs0 := Real.sqrt_nonneg 2
  have hd : (0 : ℝ) < 1 + 3 * μ := by positivity
  rw [pairVisibility, ← mul_div_assoc, lt_div_iff₀ hd, lt_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
  constructor
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (by linarith : 0 < 3 + Real.sqrt 2)]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (by linarith : 0 < 3 - Real.sqrt 2)]

/-- The same threshold in terms of `q = tanh² r`: `q < (√2 - 1)/2 ≈ 0.207`. -/
theorem chsh_gt_two_iff_tanh (r : ℝ) :
    2 < 2 * Real.sqrt 2 * pairVisibility (Real.sinh r ^ 2) ↔
      Real.tanh r ^ 2 < (Real.sqrt 2 - 1) / 2 := by
  have hq := tanh_sq_nonneg r
  rw [visibility_eq_tanh, ← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The same threshold in terms of the cross-correlation `g = 2 + 1/μ`: `g > 3 + 2√2 ≈ 5.83`. -/
theorem chsh_gt_two_iff_crossCorrelation {μ : ℝ} (hμ : 0 < μ) :
    2 < 2 * Real.sqrt 2 * pairVisibility μ ↔ 3 + 2 * Real.sqrt 2 < 2 + 1 / μ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  rw [chsh_gt_two_iff hμ.le, lt_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
  have e : 3 + 2 * Real.sqrt 2 < 2 + 1 / μ ↔ (1 + 2 * Real.sqrt 2) * μ < 1 := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hμ]
    ring_nf
  rw [e]
  constructor
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (by linarith : 0 < 1 + 2 * Real.sqrt 2)]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (by nlinarith : 0 < 2 * Real.sqrt 2 - 1)]

/-! ## G. Detector efficiency -/

/-- Coincidence rate with detectors of efficiency `ηA i`, `ηB j`: each output annihilation operator
carries `√η`. -/
noncomputable def coincRateEff (ηA ηB : Fin 2 → ℝ) (U V : BeamSplitter) (Ψ : FourIdx → ℂ)
    (i j : Fin 2) : ℝ :=
  ∑' x, ‖(Real.sqrt (ηA i) * Real.sqrt (ηB j) : ℂ) * outAmp U V Ψ i j x‖ ^ 2

/-- Efficiencies multiply the coincidence rate. -/
theorem coincRateEff_eq {ηA ηB : Fin 2 → ℝ} (hA : ∀ i, 0 ≤ ηA i) (hB : ∀ j, 0 ≤ ηB j)
    (U V : BeamSplitter) (Ψ : FourIdx → ℂ) (i j : Fin 2) :
    coincRateEff ηA ηB U V Ψ i j = ηA i * ηB j * coincRate U V Ψ i j := by
  rw [coincRateEff, coincRate, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (hA i), Real.sq_sqrt (hB j)]

/-- **Loss does not change the normalised correlation** when the two detectors on each side are
equally efficient. This is the place where fair sampling enters: the lost atoms are left out of
the normalisation. -/
theorem bellCorr_efficiency {ηA ηB : ℝ} (hA : 0 < ηA) (hB : 0 < ηB) (U V : BeamSplitter)
    (Ψ : FourIdx → ℂ) :
    normCorr (coincRateEff (fun _ => ηA) (fun _ => ηB) U V Ψ) = normCorr (coincRate U V Ψ) := by
  simp only [normCorr, coincRateEff_eq (fun _ => hA.le) (fun _ => hB.le)]
  have h : ηA * ηB ≠ 0 := (mul_pos hA hB).ne'
  symm
  rw [← mul_div_mul_left _ _ h]
  congr 1 <;> ring

end PhyslibQuantumOptics
