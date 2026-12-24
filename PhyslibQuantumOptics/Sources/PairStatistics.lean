/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.QuantumInfo.SchmidtNumber
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

/-!
# Multi-pair emission: pair statistics of spontaneous parametric sources

## Model (assumptions, all explicit)

* **Single Schmidt mode.** The source emits the two-mode squeezed vacuum
  `√(1 - q) ∑ₙ q^{n/2} |n⟩|n⟩`, `q = tanh² r ∈ [0, 1)`. The number of pairs `n` then has the
  thermal (geometric) distribution `pairProb q n = (1 - q) qⁿ`; this file starts from the
  distribution, and `SqueezedVacuum.lean` derives it from the squeezing Hamiltonian.
* **Threshold herald.** A heralding detector of efficiency `η` clicks on `n` idler photons with
  probability `1 - (1 - η)ⁿ` (each photon is lost independently with probability `1 - η`, as in
  `DetectorEfficiency.lean`).
* **Many Schmidt modes.** The photon numbers `n_k` of the Schmidt modes are pairwise independent
  random variables in `L²`, each thermal in the sense `E[n_k(n_k - 1)] = 2 E[n_k]²`. At low gain
  the mean photon numbers are proportional to the Schmidt weights, `E[n_k] = c s_k²` (hypothesis
  of `g2_schmidt`). `MultimodeSqueezing.lean` derives these hypotheses for a product of two-mode
  squeezed vacua.

## Results

* `hasSum_pairProb`, `hasSum_mean_pairProb`, `hasSum_factorial_pairProb` : normalisation, mean
  `μ = q/(1 - q)`, second factorial moment `2μ²`; `g2_thermal` : `g⁽²⁾ = 2`.
* `hasSum_pairProb_ge_one`, `hasSum_pairProb_ge_two` : `P(n ≥ 1) = q`, `P(n ≥ 2) = q²`, so a
  fraction `q` of the emission events with any pair have more than one (`multiPairFraction`).
* `hasSum_heralded`, `heralded_mean`, `g2_heralded` : with an ideal herald, the heralded signal has
  `P(m) = (1 - q) q^{m-1}`, mean `1/(1 - q)` and `g⁽²⁾_h = 2q`: low gain gives single photons.
* `heraldProb_eq` : herald efficiency `η` clicks with probability `ηq / (1 - (1 - η)q)`.
* `multiPairFraction_eff`, `multiPairFraction_eff_ge` : given a click, the probability of more
  than one pair is `q (2 - η - (1 - η) q) ≥ q`: an inefficient herald raises multi-pair
  contamination, up to `≈ 2q`.
* `factorialMoment_sum_indep` : independent thermal modes, `N = ∑ n_k`:
  `E[N(N - 1)] = (∑ μ_k)² + ∑ μ_k²`, so `g2_sum_indep` : `g⁽²⁾ = 1 + ∑ μ_k² / (∑ μ_k)²`.
* `g2_schmidt` : with `μ_k = c s_k²` (low gain), the unheralded `g⁽²⁾` of one arm is
  `1 + 1/K`, `K` the effective Schmidt number of the pair state (`SchmidtNumber.lean`).

All results are fully proved (no `sorry`, no extra axioms).
-/

open MeasureTheory ProbabilityTheory

namespace PhyslibQuantumOptics

section SingleMode

variable {q : ℝ}

/-- Thermal pair-number distribution `(1 - q) qⁿ` of a two-mode squeezed vacuum. -/
noncomputable def pairProb (q : ℝ) (n : ℕ) : ℝ := (1 - q) * q ^ n

theorem hasSum_pairProb (h0 : 0 ≤ q) (h1 : q < 1) : HasSum (pairProb q) 1 := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - q)
  rwa [mul_inv_cancel₀ (by linarith)] at this

private lemma norm_lt_one (h0 : 0 ≤ q) (h1 : q < 1) : ‖q‖ < 1 := by
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

/-- Mean pair number `μ = q / (1 - q)`. -/
theorem hasSum_mean_pairProb (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * pairProb q n) (q / (1 - q)) := by
  have := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one h0 h1)).mul_left (1 - q)
  have hq : (1 - q) ≠ 0 := by linarith
  convert this using 1
  · funext n; simp only [pairProb]; ring
  · field_simp

private lemma hasSum_factorial_geometric (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * q ^ n) (2 * q ^ 2 / (1 - q) ^ 3) := by
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one (norm_lt_one h0 h1)
  have h1' := hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one h0 h1)
  have hq : (1 - q) ≠ 0 := by linarith
  convert h2.sub h1' using 1
  · funext n; ring
  · field_simp; ring

/-- Second factorial moment `E[n(n - 1)] = 2 μ²`. -/
theorem hasSum_factorial_pairProb (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * pairProb q n) (2 * (q / (1 - q)) ^ 2) := by
  have := (hasSum_factorial_geometric h0 h1).mul_left (1 - q)
  have hq : (1 - q) ≠ 0 := by linarith
  convert this using 1
  · funext n; simp only [pairProb]; ring
  · field_simp

/-- **Thermal statistics**: `g⁽²⁾(0) = E[n(n - 1)] / E[n]² = 2` for every `q ∈ (0, 1)`. -/
theorem g2_thermal (h0 : 0 < q) (h1 : q < 1) :
    (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * pairProb q n) /
        (∑' n : ℕ, (n : ℝ) * pairProb q n) ^ 2 = 2 := by
  rw [(hasSum_factorial_pairProb h0.le h1).tsum_eq, (hasSum_mean_pairProb h0.le h1).tsum_eq]
  have : q / (1 - q) ≠ 0 := div_ne_zero h0.ne' (by linarith)
  field_simp

/-- `P(n ≥ 1) = q`. -/
theorem hasSum_pairProb_ge_one (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n => pairProb q (n + 1)) q := by
  have := (hasSum_pairProb h0 h1).mul_left q
  rw [mul_one] at this
  convert this using 1; funext n; simp only [pairProb, pow_succ]; ring

/-- `P(n ≥ 2) = q²`. -/
theorem hasSum_pairProb_ge_two (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n => pairProb q (n + 2)) (q ^ 2) := by
  have := (hasSum_pairProb h0 h1).mul_left (q ^ 2)
  rw [mul_one] at this
  convert this using 1; funext n; simp only [pairProb, pow_add]; ring

/-- **Multi-pair fraction**: among emission events with at least one pair, a fraction `q` have
two or more. -/
theorem multiPairFraction (h0 : 0 < q) (h1 : q < 1) :
    (∑' n, pairProb q (n + 2)) / (∑' n, pairProb q (n + 1)) = q := by
  rw [(hasSum_pairProb_ge_two h0.le h1).tsum_eq, (hasSum_pairProb_ge_one h0.le h1).tsum_eq]
  field_simp

/-- Ideal herald (clicks iff `n ≥ 1`): the heralded signal has `m = n + 1` photons with
probability `pairProb q (m - 1)`, i.e. `(1 - q) qⁿ` for `m = n + 1`. -/
theorem hasSum_heralded (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun n => pairProb q (n + 1) / q) 1 := by
  have := (hasSum_pairProb_ge_one h0.le h1).div_const q
  rwa [div_self h0.ne'] at this

/-- Heralded mean photon number `1 / (1 - q)`. -/
theorem heralded_mean (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * pairProb q n) (1 / (1 - q)) := by
  have := (hasSum_mean_pairProb h0 h1).add (hasSum_pairProb h0 h1)
  have hq : (1 - q) ≠ 0 := by linarith
  convert this using 1
  · funext n; ring
  · field_simp; ring

/-- Heralded second factorial moment `E[m(m - 1)] = 2q / (1 - q)²`. -/
theorem heralded_factorial (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (n : ℝ) * pairProb q n) (2 * q / (1 - q) ^ 2) := by
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one (norm_lt_one h0 h1)).add
    (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one h0 h1))
  have := h2.mul_left (1 - q)
  have hq : (1 - q) ≠ 0 := by linarith
  convert this using 1
  · funext n; simp only [pairProb]; ring
  · field_simp; ring

/-- **Heralded `g⁽²⁾_h = 2q`**: an ideally heralded photon from a single-mode source approaches a
single photon (`g⁽²⁾ → 0`) as `q → 0`. -/
theorem g2_heralded (h0 : 0 ≤ q) (h1 : q < 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) * (n : ℝ) * pairProb q n) /
        (∑' n : ℕ, ((n : ℝ) + 1) * pairProb q n) ^ 2 = 2 * q := by
  rw [(heralded_factorial h0 h1).tsum_eq, (heralded_mean h0 h1).tsum_eq]
  have hq : (1 - q) ≠ 0 := by linarith
  field_simp

/-- Click probability of a threshold detector of efficiency `η` on `n` photons. -/
noncomputable def thresholdClick (η : ℝ) (n : ℕ) : ℝ := 1 - (1 - η) ^ n

/-- **Herald probability** with efficiency `η`: `∑ₙ P(n)(1 - (1 - η)ⁿ) = ηq / (1 - (1 - η)q)`. -/
theorem heraldProb_eq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n => pairProb q n * thresholdClick η n) (η * q / (1 - (1 - η) * q)) := by
  have hr0 : 0 ≤ (1 - η) * q := mul_nonneg (by linarith) h0
  have hr1 : (1 - η) * q < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - q)
  have := (hasSum_pairProb h0 h1).sub hg
  have hd : 1 - (1 - η) * q ≠ 0 := by linarith
  convert this using 1
  · funext n; simp only [pairProb, thresholdClick, mul_pow]; ring
  · rw [eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div, div_eq_one_iff_eq hd]; ring

/-- **Multi-pair fraction given a herald click** (efficiency `η > 0`): the probability that more
than one pair was emitted is `q (2 - η - (1 - η) q)`. Here `P(click, n = 1) = (1 - q) q η`. -/
theorem multiPairFraction_eff {η : ℝ} (hη0 : 0 < η) (h0 : 0 < q) (h1 : q < 1) :
    1 - pairProb q 1 * thresholdClick η 1 / (η * q / (1 - (1 - η) * q)) =
      q * (2 - η - (1 - η) * q) := by
  have hd : 1 - (1 - η) * q ≠ 0 := by nlinarith
  simp only [pairProb, thresholdClick, pow_one]
  field_simp
  ring

/-- An inefficient herald never lowers the multi-pair fraction below the ideal `q`. -/
theorem multiPairFraction_eff_ge {η : ℝ} (hη1 : η ≤ 1) (h0 : 0 ≤ q) (h1 : q < 1) :
    q ≤ q * (2 - η - (1 - η) * q) := by
  have : 1 ≤ 2 - η - (1 - η) * q := by nlinarith
  nlinarith

end SingleMode

section MultiMode

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Factorial moment of independent thermal modes.** If the mode photon numbers `n_k` are
pairwise independent, in `L²`, and thermal (`E[n_k(n_k - 1)] = 2 E[n_k]²`), then the total
`N = ∑ n_k` has `E[N(N - 1)] = (∑ μ_k)² + ∑ μ_k²`. -/
theorem factorialMoment_sum_indep (n : κ → Ω → ℝ) (hL2 : ∀ k, MemLp (n k) 2 P)
    (hind : Pairwise fun j k => IndepFun (n j) (n k) P)
    (hth : ∀ k, ∫ ω, n k ω * (n k ω - 1) ∂P = 2 * (∫ ω, n k ω ∂P) ^ 2) :
    ∫ ω, (∑ k, n k ω) * ((∑ k, n k ω) - 1) ∂P =
      (∑ k, ∫ ω, n k ω ∂P) ^ 2 + ∑ k, (∫ ω, n k ω ∂P) ^ 2 := by
  set μ : κ → ℝ := fun k => ∫ ω, n k ω ∂P
  have hint : ∀ k, Integrable (n k) P := fun k => (hL2 k).integrable one_le_two
  have hint2 : ∀ j k, Integrable (fun ω => n j ω * n k ω) P := fun j k =>
    (hL2 j).integrable_mul (hL2 k)
  have hpair : ∀ j k, ∫ ω, n j ω * n k ω ∂P = μ j * μ k + if j = k then μ k ^ 2 + μ k else 0 := by
    intro j k
    rcases eq_or_ne j k with rfl | hjk
    · have h : (fun ω => n j ω * n j ω) = fun ω => n j ω * (n j ω - 1) + n j ω := by
        funext ω; ring
      have hi : Integrable (fun ω => n j ω * (n j ω - 1)) P := by
        have := (hint2 j j).sub (hint j)
        convert this using 1; funext ω; simp; ring
      rw [h, integral_add hi (hint j), hth j]
      simp only [↓reduceIte]
      ring
    · simp only [hjk, ↓reduceIte, add_zero]
      exact (hind hjk).integral_fun_mul_eq_mul_integral
        (hL2 j).aestronglyMeasurable (hL2 k).aestronglyMeasurable
  have hexp : (fun ω => (∑ k, n k ω) * ((∑ k, n k ω) - 1)) =
      fun ω => (∑ j, ∑ k, n j ω * n k ω) - ∑ k, n k ω := by
    funext ω; rw [mul_sub, mul_one, Finset.sum_mul_sum]
  rw [hexp, integral_sub (integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hint2 j k) (integrable_finsetSum _ fun k _ => hint k),
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint2 j k,
    integral_finsetSum _ fun k _ => hint k]
  simp_rw [integral_finsetSum _ fun k _ => hint2 _ k, hpair]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul_sum, μ]
  ring

/-- **`g⁽²⁾` of a sum of independent thermal modes**: `1 + ∑ μ_k² / (∑ μ_k)²`. -/
theorem g2_sum_indep (n : κ → Ω → ℝ) (hL2 : ∀ k, MemLp (n k) 2 P)
    (hind : Pairwise fun j k => IndepFun (n j) (n k) P)
    (hth : ∀ k, ∫ ω, n k ω * (n k ω - 1) ∂P = 2 * (∫ ω, n k ω ∂P) ^ 2)
    (hμ : ∫ ω, ∑ k, n k ω ∂P ≠ 0) :
    (∫ ω, (∑ k, n k ω) * ((∑ k, n k ω) - 1) ∂P) / (∫ ω, ∑ k, n k ω ∂P) ^ 2 =
      1 + (∑ k, (∫ ω, n k ω ∂P) ^ 2) / (∑ k, ∫ ω, n k ω ∂P) ^ 2 := by
  have hint : ∀ k, Integrable (n k) P := fun k => (hL2 k).integrable one_le_two
  rw [integral_finsetSum _ fun k _ => hint k] at hμ ⊢
  rw [factorialMoment_sum_indep n hL2 hind hth, add_div, div_self (pow_ne_zero 2 hμ)]

/-- **Unheralded `g⁽²⁾ = 1 + 1/K`.** Independent thermal Schmidt modes whose mean photon numbers
are proportional to the Schmidt weights (`E[n_k] = c s_k²`, `c > 0`; the low-gain regime) give one
arm of the source `g⁽²⁾ = 1 + 1/K`, `K` the effective Schmidt number of the pair state `ψ`. -/
theorem g2_schmidt {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ψ : Ket (d₁ × d₂)) (D : SchmidtDecomposition (coeffMatrix ψ)) (n : d₁ → Ω → ℝ)
    (hL2 : ∀ k, MemLp (n k) 2 P) (hind : Pairwise fun j k => IndepFun (n j) (n k) P)
    (hth : ∀ k, ∫ ω, n k ω * (n k ω - 1) ∂P = 2 * (∫ ω, n k ω ∂P) ^ 2)
    (c : ℝ) (hc : 0 < c) (hμ : ∀ k, ∫ ω, n k ω ∂P = c * D.s k ^ 2) :
    (∫ ω, (∑ k, n k ω) * ((∑ k, n k ω) - 1) ∂P) / (∫ ω, ∑ k, n k ω ∂P) ^ 2 =
      1 + 1 / effectiveSchmidtNumber ψ := by
  have hint : ∀ k, Integrable (n k) P := fun k => (hL2 k).integrable one_le_two
  have hsum : ∑ k, ∫ ω, n k ω ∂P = c := by
    simp only [hμ, ← Finset.mul_sum, D.sum_sq, mul_one]
  have hμ0 : ∫ ω, ∑ k, n k ω ∂P ≠ 0 := by
    rw [integral_finsetSum _ fun k _ => hint k, hsum]; exact hc.ne'
  rw [g2_sum_indep n hL2 hind hth hμ0, hsum, effectiveSchmidtNumber_eq ψ D, one_div_one_div]
  simp only [hμ, mul_pow, ← pow_mul, ← Finset.mul_sum]
  field_simp

end MultiMode

end PhyslibQuantumOptics
