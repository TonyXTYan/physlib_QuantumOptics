/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.HomodyneControl

/-!
# Exact sign probabilities for a correlated pair

At analogue correlation 1/2, cyclically changing the reference point
among 0, x and y preserves the law of the differences. The three cyclic
choices and their negatives exhaust the six strict rankings. In two of
the six pairs both differences are positive, in two both are negative,
and each opposite-sign pattern occurs once. Ties have zero probability.

This argument uses only Gaussian characteristic functions and symmetry.
It avoids assuming a formula for the sign correlation.
-/

namespace PhyslibQuantumOptics.Homodyne

open MeasureTheory ProbabilityTheory PhyslibQuantumMechanics CV
noncomputable section

/-- The first coordinate has the expected Gaussian law at any phases. -/
theorem first_gaussian (r θ φ : ℝ) :
    (law r θ φ).map Prod.fst = gaussianReal 0 (variance r) := by
  apply Measure.ext_of_charFun
  funext t
  have h := spectrum r θ φ t 0
  rw [charFun_apply_real, integral_map measurable_fst.aemeasurable (by fun_prop),
    charFun_gaussianReal]
  simp only [transform, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, Complex.ofReal_mul] at h
  rw [h, Complex.ofReal_exp]
  congr 1
  push_cast
  change _ = _ - (↑(A r / 2) : ℂ) * _ / _
  push_cast
  ring

/-- A sign threshold has no atom at the tie. -/
theorem first_nonzero (r θ φ : ℝ) :
    ∀ᵐ z ∂law r θ φ, z.1 ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 (variance r)) :=
    nullSingletonClass_gaussianReal (variance_pos r).ne'
  have h := measure_singleton (μ := gaussianReal 0 (variance r)) (0:ℝ)
  rw [← first_gaussian r θ φ, Measure.map_apply measurable_fst (measurableSet_singleton _)] at h
  rw [ae_iff]
  simpa [Set.preimage] using h

/-- Changing the reference from u to v takes (u−v,u−w) to (v−w,v−u). -/
def cycle (z : ℝ × ℝ) : ℝ × ℝ := (z.2 - z.1, -z.1)

private theorem transform_linear (ν : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ)
    (hf : Measurable f) (t s c d : ℝ)
    (h : ∀ z, t * (f z).1 + s * (f z).2 = c*z.1 + d*z.2) :
    transform (ν.map f) t s = transform ν c d := by
  rw [transform, integral_map hf.aemeasurable (by fun_prop), transform]
  simp_rw [h]

/-- Simultaneous reversal of the two signs preserves the analogue law. -/
theorem sign_reversal (r θ φ : ℝ) :
    MeasurePreserving (fun z => -z) (law r θ φ) (law r θ φ) := by
  refine ⟨measurable_neg, law_unique ?_⟩
  intro t s
  rw [transform_linear _ _ measurable_neg t s (-t) (-s)
    (by intro z; simp), spectrum]
  congr 2
  ring

/-- Cyclic invariance is specific to correlation 1/2. -/
theorem cyclic {r θ φ : ℝ} (h : 2 * B r * Real.cos (θ+φ) = A r) :
    MeasurePreserving cycle (law r θ φ) (law r θ φ) := by
  have hm : Measurable cycle := by unfold cycle; fun_prop
  refine ⟨hm, law_unique ?_⟩
  intro t s
  rw [transform_linear _ _ hm t s (-t-s) t (by intro z; dsimp [cycle]; ring), spectrum, h]
  congr 2
  ring

private theorem no_ties {r θ φ : ℝ} (h : 2 * B r * Real.cos (θ+φ) = A r) :
    ∀ᵐ z ∂law r θ φ, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ z.2 := by
  have hn := first_nonzero r θ φ
  have hc := cyclic h
  have pull (P : ℝ × ℝ → ℝ × ℝ) (hp : MeasurePreserving P (law r θ φ) (law r θ φ)) :
      ∀ᵐ z ∂law r θ φ, (P z).1 ≠ 0 := by
    apply (ae_map_iff hp.measurable.aemeasurable (p := fun z => z.1 ≠ 0)
      (by exact (measurableSet_singleton (0:ℝ)).compl.preimage measurable_fst)).mp
    rw [hp.map_eq]
    exact hn
  filter_upwards [hn, pull _ hc, pull _ (hc.comp hc)] with z h1 h2 h3
  simp only [Function.comp_apply, cycle] at h2 h3
  exact ⟨h1, by intro he; apply h3; linarith, by intro he; apply h2; linarith⟩

private def both (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := F z + F (-z)

private theorem integral_preserved {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}
    (hg : MeasurePreserving g μ μ) {F : ℝ × ℝ → ℝ} (hf : Measurable F) :
    (∫ z, F (g z) ∂μ) = ∫ z, F z ∂μ := by
  rw [← integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable, hg.map_eq]

private theorem sixfold {r θ φ : ℝ} (h : 2 * B r * Real.cos (θ+φ) = A r)
    (F : ℝ × ℝ → ℝ) (hm : Measurable F) (hi : Integrable F (law r θ φ)) (n : ℝ)
    (hcount : ∀ z, z.1 ≠ 0 → z.2 ≠ 0 → z.1 ≠ z.2 →
      both F z + both F (cycle z) + both F (cycle (cycle z)) = n) :
    (∫ z, F z ∂law r θ φ) = n/6 := by
  have hc := cyclic h
  have hn := sign_reversal r θ φ
  have hh : Measurable (both F) := hm.add (hm.comp measurable_neg)
  have ih : Integrable (both F) (law r θ φ) :=
    hi.add ((hn.integrable_comp hm.aestronglyMeasurable).mpr hi)
  have is : (∫ z, both F z ∂law r θ φ) = (∫ z, F z ∂law r θ φ) + ∫ z, F z ∂law r θ φ := by
    have hi' : Integrable (fun z => F (-z)) (law r θ φ) :=
      (hn.integrable_comp hm.aestronglyMeasurable).mpr hi
    simp only [both]
    rw [integral_add hi hi', integral_preserved hn hm]
  have he : (∫ z, both F z + both F (cycle z) + both F (cycle (cycle z)) ∂law r θ φ) = n := by
    have hh' : ∀ᵐ z ∂law r θ φ,
        both F z + both F (cycle z) + both F (cycle (cycle z)) = n := by
      filter_upwards [no_ties h] with z hz
      exact hcount z hz.1 hz.2.1 hz.2.2
    rw [integral_congr_ae hh']
    simp
  have ic : Integrable (fun z => both F (cycle z)) (law r θ φ) := (hc.integrable_comp hh.aestronglyMeasurable).mpr ih
  have icc : Integrable (fun z => both F (cycle (cycle z))) (law r θ φ) := ((hc.comp hc).integrable_comp hh.aestronglyMeasurable).mpr ih
  have hc' : (∫ z, both F (cycle (cycle z)) ∂law r θ φ) = ∫ z, both F z ∂law r θ φ :=
    integral_preserved (hc.comp hc) hh
  have hi2 : Integrable (fun z => both F z + both F (cycle z)) (law r θ φ) := ih.add ic
  rw [integral_add hi2 icc, integral_add ih ic, integral_preserved hc hh, hc', is] at he
  linarith


private def signs (a b : Bool) (z : ℝ × ℝ) :=
  signBin.mass false a z.1 * signBin.mass false b z.2

private theorem sign_count (a b : Bool) (z : ℝ × ℝ)
    (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) (hd : z.1 ≠ z.2) :
    both (signs a b) z + both (signs a b) (cycle z) +
      both (signs a b) (cycle (cycle z)) = if a = b then 2 else 1 := by
  have h₁ : (cycle (cycle z)).1 = -z.2 := by simp [cycle]; ring
  have h₂ : (cycle (cycle z)).2 = -(z.2 - z.1) := rfl
  simp only [both, signs, signBin, threshold, Pi.zero_apply, Prod.fst_neg, Prod.snd_neg,
    h₁, h₂]
  simp only [cycle, neg_neg, neg_sub, sub_nonneg, neg_nonneg]
  rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hd with hd | hd <;>
    first | linarith | (cases a <;> cases b <;>
      norm_num [hx.le, hy.le, hd.le, not_le.mpr hx, not_le.mpr hy, not_le.mpr hd])

private theorem sign_measurable (a b : Bool) : Measurable (signs a b) :=
  ((signBin.measurable false a).comp measurable_fst).mul
    ((signBin.measurable false b).comp measurable_snd)

private theorem sign_norm (a b : Bool) (z : ℝ × ℝ) : ‖signs a b z‖ ≤ 1 := by
  by_cases hx : 0 ≤ z.1 <;> by_cases hy : 0 ≤ z.2 <;>
    cases a <;> cases b <;> simp [signs, signBin, threshold, hx, hy]

/-- Exactly two of the six ranks produce each same-sign pair and one
produces each specified opposite-sign pair. -/
theorem ranked {r θ φ : ℝ} (h : 2 * B r * Real.cos (θ+φ) = A r) (x y a b : Bool) :
    (∫ z, signBin.mass x a z.1 * signBin.mass y b z.2 ∂law r θ φ) =
      (if a = b then 2 else 1) / 6 := by
  have hi : Integrable (signs a b) (law r θ φ) :=
    (integrable_const (1:ℝ)).mono' (sign_measurable a b).aestronglyMeasurable
      (Filter.Eventually.of_forall (sign_norm a b))
  exact sixfold h _ (sign_measurable a b) hi _ (sign_count a b)


/-- Reversing the sign of the correlation interchanges one arm’s two
bins almost surely. -/
theorem ranked_neg {r θ φ : ℝ} (h : 2 * B r * Real.cos (θ+φ) = -A r) (x y a b : Bool) :
    (∫ z, signBin.mass x a z.1 * signBin.mass y b z.2 ∂law r θ φ) =
      (if a = b then 1 else 2) / 6 := by
  let f := fun z : ℝ × ℝ => (-z.1, z.2)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hp : 2 * B r * Real.cos (θ + (φ + Real.pi)) = A r := by
    rw [← add_assoc, Real.cos_add_pi, mul_neg, h, neg_neg]
  have he : (law r θ (φ + Real.pi)).map f = law r θ φ := by
    apply law_unique
    intro t s
    rw [transform_linear _ _ hm t s (-t) s (by intro z; dsimp [f]; ring), spectrum, h, hp]
    congr 2
    ring
  have hg : Measurable (fun z : ℝ × ℝ => signBin.mass x a z.1 * signBin.mass y b z.2) :=
    ((signBin.measurable x a).comp measurable_fst).mul
      ((signBin.measurable y b).comp measurable_snd)
  rw [← he, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  refine Eq.trans ?_ ((ranked hp x y (!a) b).trans ?_)
  · apply integral_congr_ae
    filter_upwards [first_nonzero r θ (φ + Real.pi)] with z hz
    rcases lt_or_gt_of_ne hz with hz | hz <;> cases a <;>
      simp [signBin, threshold, f, hz.le, not_le.mpr hz]
  · cases a <;> cases b <;> simp

end
end PhyslibQuantumOptics.Homodyne
