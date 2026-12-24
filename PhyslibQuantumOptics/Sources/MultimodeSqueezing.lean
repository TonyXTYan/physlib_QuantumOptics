/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.SqueezedVacuum
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Many independently squeezed pairs of modes

## Overview

`PairStatistics.lean` treats a source with many Schmidt modes under the hypotheses that the mode
numbers are independent, square-integrable and thermal, with means proportional to the Schmidt
weights at low gain. Here those hypotheses are derived for the product state `⨂ₖ |tmsv rₖ⟩`, one
two-mode squeezed vacuum for each Schmidt mode.

## Results

* `squeezedNumbers` : the joint distribution of the pair numbers; `squeezedNumbers_singleton` : it
  is the Born rule `∏ₖ |⟨Nₖ, Nₖ | tmsv rₖ⟩|²` of the product state.
* `memLp_number`, `integral_number`, `thermal_number`, `indepFun_number` : the hypotheses of
  `g2_sum_indep`, proved, with `E[nₖ] = sinh² rₖ`.
* `g2_squeezed` : `g⁽²⁾ = 1 + ∑ₖ sinh⁴ rₖ / (∑ₖ sinh² rₖ)²` for one arm, at any gain.
* `tendsto_g2_lowGain`, `tendsto_g2_schmidt` : with `rₖ = x sₖ`, `g⁽²⁾ → 1 + ∑ sₖ⁴/(∑ sₖ²)²` as
  `x → 0`, which is `1 + 1/K` when `sₖ` are the Schmidt coefficients of the pair state.

## Hypotheses

The source is a product of two-mode squeezers, one for each Schmidt mode, with gains `x sₖ`. That a
quadratic pump Hamiltonian splits this way (Bloch–Messiah) is not proved here.
-/

open MeasureTheory ProbabilityTheory

namespace PhyslibQuantumOptics

section OneMode

variable {q : ℝ}

/-- The thermal distribution as a probability mass function on `ℕ`. -/
noncomputable def thermalPMF (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (pairProb q n), by
    have hs := hasSum_pairProb h0 h1
    have hn : ∀ n, 0 ≤ pairProb q n := fun n => by
      have : 0 ≤ 1 - q := by linarith
      unfold pairProb; positivity
    have := ENNReal.ofReal_tsum_of_nonneg hn hs.summable
    rw [hs.tsum_eq, ENNReal.ofReal_one] at this
    rw [this]
    exact CompleteLattice.summable.hasSum⟩

lemma pairProb_nonneg (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) : 0 ≤ pairProb q n := by
  have : 0 ≤ 1 - q := by linarith
  unfold pairProb; positivity

lemma thermalPMF_apply (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    thermalPMF q h0 h1 n = ENNReal.ofReal (pairProb q n) := rfl

/-- Averages over the thermal distribution are sums against `pairProb`. -/
lemma integral_thermal (h0 : 0 ≤ q) (h1 : q < 1) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {s : ℝ}
    (hs : HasSum (fun n => f n * pairProb q n) s) :
    Integrable f (thermalPMF q h0 h1).toMeasure ∧ ∫ n, f n ∂(thermalPMF q h0 h1).toMeasure = s := by
  have hp := pairProb_nonneg h0 h1
  have hi : Integrable f (thermalPMF q h0 h1).toMeasure := by
    refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable']
    have e : ∀ n, ‖f n‖ₑ * (thermalPMF q h0 h1).toMeasure {n} =
        ENNReal.ofReal (f n * pairProb q n) := fun n => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), thermalPMF_apply,
        Real.eNorm_eq_ofReal (hf n), ENNReal.ofReal_mul (hf n)]
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hf n) (hp n)) hs.summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [PMF.integral_eq_tsum _ _ hi, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [thermalPMF_apply, ENNReal.toReal_ofReal (hp n), smul_eq_mul, mul_comm]

lemma hasSum_sq_pairProb (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * pairProb q n) (2 * (q / (1 - q)) ^ 2 + q / (1 - q)) := by
  refine ((hasSum_factorial_pairProb h0 h1).add (hasSum_mean_pairProb h0 h1)).congr_fun fun n => ?_
  ring

end OneMode

section Product

variable {κ : Type*} [Fintype κ]

/-- Joint distribution of the pair numbers of independently squeezed mode pairs with gains `rₖ`. -/
noncomputable def squeezedNumbers (r : κ → ℝ) : Measure (κ → ℕ) :=
  Measure.pi fun k => (thermalPMF (Real.tanh (r k) ^ 2) (tanh_sq_nonneg _)
    (tanh_sq_lt_one _)).toMeasure

instance (r : κ → ℝ) : IsProbabilityMeasure (squeezedNumbers r) := by
  unfold squeezedNumbers; infer_instance

/-- **Born rule for the product state** `⨂ₖ |tmsv rₖ uₖ⟩`: the probability of `Nₖ` pairs in each
mode pair `k` is `∏ₖ |⟨Nₖ, Nₖ | tmsv rₖ uₖ⟩|²`. -/
theorem squeezedNumbers_singleton (r : κ → ℝ) (u : κ → ℂ) (hu : ∀ k, ‖u k‖ = 1) (N : κ → ℕ) :
    squeezedNumbers r {N} =
      ENNReal.ofReal (∏ k, ‖tmsv (r k) (u k) (hu k) (N k, N k)‖ ^ 2) := by
  rw [squeezedNumbers, Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun k _ => sq_nonneg _]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), thermalPMF_apply, normSq_tmsv,
    ite_eq_left rfl]

/-- An average over one mode's number, in the joint distribution. -/
lemma integral_squeezedNumbers (r : κ → ℝ) (k : κ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {s : ℝ}
    (hs : HasSum (fun n => f n * pairProb (Real.tanh (r k) ^ 2) n) s) :
    Integrable (fun ω : κ → ℕ => f (ω k)) (squeezedNumbers r) ∧
      ∫ ω, f (ω k) ∂squeezedNumbers r = s := by
  obtain ⟨hi, he⟩ := integral_thermal (tanh_sq_nonneg _) (tanh_sq_lt_one _) hf hs
  refine ⟨?_, ?_⟩
  · exact (measurePreserving_eval _ k).integrable_comp_of_integrable hi
  · rw [squeezedNumbers, integral_comp_eval hi.aestronglyMeasurable, he]

theorem memLp_number (r : κ → ℝ) (k : κ) :
    MemLp (fun ω : κ → ℕ => (ω k : ℝ)) 2 (squeezedNumbers r) := by
  rw [memLp_two_iff_integrable_sq]
  · exact (integral_squeezedNumbers r k (fun n => sq_nonneg (n : ℝ))
      (hasSum_sq_pairProb (tanh_sq_nonneg _) (tanh_sq_lt_one _))).1
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply k)
      |>.aestronglyMeasurable

/-- `E[nₖ] = sinh² rₖ`. -/
theorem integral_number (r : κ → ℝ) (k : κ) :
    ∫ ω, (ω k : ℝ) ∂squeezedNumbers r = Real.sinh (r k) ^ 2 := by
  rw [← tanh_sq_div]
  exact (integral_squeezedNumbers r k (fun n => Nat.cast_nonneg n)
    (hasSum_mean_pairProb (tanh_sq_nonneg _) (tanh_sq_lt_one _))).2

/-- Each mode is thermal: `E[nₖ(nₖ - 1)] = 2 E[nₖ]²`. -/
theorem thermal_number (r : κ → ℝ) (k : κ) :
    ∫ ω, (ω k : ℝ) * ((ω k : ℝ) - 1) ∂squeezedNumbers r =
      2 * (∫ ω, (ω k : ℝ) ∂squeezedNumbers r) ^ 2 := by
  rw [integral_number, ← tanh_sq_div]
  refine (integral_squeezedNumbers r k (f := fun n => (n : ℝ) * ((n : ℝ) - 1)) (fun n => ?_)
    (hasSum_factorial_pairProb (tanh_sq_nonneg _) (tanh_sq_lt_one _))).2
  cases n with
  | zero => simp
  | succ n => push_cast; rw [add_sub_cancel_right]; positivity

/-- The mode numbers are pairwise independent. -/
theorem indepFun_number (r : κ → ℝ) :
    Pairwise fun j k => IndepFun (fun ω : κ → ℕ => (ω j : ℝ)) (fun ω => (ω k : ℝ))
      (squeezedNumbers r) := fun _ _ hjk =>
  (iIndepFun_pi (μ := fun k => (thermalPMF (Real.tanh (r k) ^ 2) (tanh_sq_nonneg _)
    (tanh_sq_lt_one _)).toMeasure) (X := fun _ (n : ℕ) => (n : ℝ))
    fun _ => (measurable_of_countable _).aemeasurable).indepFun hjk

/-- **`g⁽²⁾` of one arm of a multimode squeezed source**, at any gain:
`1 + ∑ₖ sinh⁴ rₖ / (∑ₖ sinh² rₖ)²`. -/
theorem g2_squeezed [DecidableEq κ] (r : κ → ℝ) (hr : ∃ k, r k ≠ 0) :
    (∫ ω, (∑ k, (ω k : ℝ)) * ((∑ k, (ω k : ℝ)) - 1) ∂squeezedNumbers r) /
        (∫ ω, ∑ k, (ω k : ℝ) ∂squeezedNumbers r) ^ 2 =
      1 + (∑ k, Real.sinh (r k) ^ 4) / (∑ k, Real.sinh (r k) ^ 2) ^ 2 := by
  have hint : ∀ k, Integrable (fun ω : κ → ℕ => (ω k : ℝ)) (squeezedNumbers r) := fun k =>
    (memLp_number r k).integrable one_le_two
  have hsum : ∫ ω, ∑ k, (ω k : ℝ) ∂squeezedNumbers r = ∑ k, Real.sinh (r k) ^ 2 := by
    rw [integral_finsetSum _ fun k _ => hint k]
    simp only [integral_number]
  have h0 : ∫ ω, ∑ k, (ω k : ℝ) ∂squeezedNumbers r ≠ 0 := by
    rw [hsum]
    obtain ⟨k, hk⟩ := hr
    have hk' : 0 < Real.sinh (r k) ^ 2 := by
      have : Real.sinh (r k) ≠ 0 := by rwa [ne_eq, Real.sinh_eq_zero]
      positivity
    exact (hk'.trans_le (Finset.single_le_sum (f := fun k => Real.sinh (r k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))).ne'
  rw [g2_sum_indep (fun k (ω : κ → ℕ) => (ω k : ℝ)) (memLp_number r) (indepFun_number r)
    (thermal_number r) h0]
  simp only [integral_number, ← pow_mul]

/-- **Low gain.** With gains `rₖ = x sₖ`, `g⁽²⁾ → 1 + ∑ sₖ⁴/(∑ sₖ²)²` as `x → 0`. -/
theorem tendsto_g2_lowGain (s : κ → ℝ) (hs : ∑ k, s k ^ 2 ≠ 0) :
    Filter.Tendsto (fun x : ℝ => 1 + (∑ k, Real.sinh (x * s k) ^ 4) /
        (∑ k, Real.sinh (x * s k) ^ 2) ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 + (∑ k, s k ^ 4) / (∑ k, s k ^ 2) ^ 2)) := by
  have h1 : ∀ k, Filter.Tendsto (fun x : ℝ => Real.sinh (x * s k) / x) (nhdsWithin 0 {0}ᶜ)
      (nhds (s k)) := fun k => by
    have hd : HasDerivAt (fun x : ℝ => Real.sinh (x * s k)) (s k) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (s k)).sinh
      simpa using this
    have := hd.tendsto_slope
    refine this.congr fun x => ?_
    simp [slope_def_field]
  have h2 := (tendsto_finsetSum Finset.univ fun k _ => (h1 k).pow 4).div
    ((tendsto_finsetSum Finset.univ fun k _ => (h1 k).pow 2).pow 2) (pow_ne_zero 2 hs)
  refine (h2.const_add 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  simp only [Pi.div_apply, div_pow, ← Finset.sum_div]
  congr 1
  by_cases h : (∑ k, Real.sinh (x * s k) ^ 2) = 0
  · simp [h]
  · field_simp

/-- **`g⁽²⁾ → 1 + 1/K` at low gain**, when the gains are `x` times the Schmidt coefficients of the
pair state `ψ` and `K` is its effective Schmidt number. -/
theorem tendsto_g2_schmidt {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) (D : SchmidtDecomposition (coeffMatrix ψ)) :
    Filter.Tendsto (fun x : ℝ =>
      (∫ ω, (∑ k, (ω k : ℝ)) * ((∑ k, (ω k : ℝ)) - 1) ∂squeezedNumbers fun k => x * D.s k) /
        (∫ ω, ∑ k, (ω k : ℝ) ∂squeezedNumbers fun k => x * D.s k) ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 + 1 / effectiveSchmidtNumber ψ)) := by
  have hs : ∑ k, D.s k ^ 2 ≠ 0 := by rw [D.sum_sq]; exact one_ne_zero
  have h := tendsto_g2_lowGain D.s hs
  have e : (∑ k, D.s k ^ 4) / (∑ k, D.s k ^ 2) ^ 2 = 1 / effectiveSchmidtNumber ψ := by
    rw [D.sum_sq, effectiveSchmidtNumber_eq ψ D, one_div_one_div]; simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  obtain ⟨k, hk⟩ : ∃ k, D.s k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs (by simp [hcon])
  rw [g2_squeezed _ ⟨k, mul_ne_zero hx' hk⟩]

end Product

end PhyslibQuantumOptics
