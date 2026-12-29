/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.Eberhard
import PhyslibQuantumMechanics.Nonlocality.FineHidden
import PhyslibQuantumMechanics.Nonlocality.CHSHConditional

/-!
# Optical click laws as binary Bell tables

A click at the designated port scores true, a miss or any other result
scores false. Each herald yields a pair of bits. The Clauser–Horne score
is one quarter of the excess above two in the signed CHSH score.

* `Law.local_iff_polytope` identifies the optical hidden-state model
  with the convex hull of the sixteen deterministic answer plans.
* `Law.local_iff_facets` gives an exact test using all eight inequalities.
* `Law.records` puts a probability measure on both settings and both
  answers, sampling the four setting pairs uniformly.

No independence between the two observed outputs is assumed. In a local
model they factor only conditionally on the hidden state. Uniform sampling
in the alternative law does not certify independence of a setting source
from a hypothetical local device.
-/

namespace PhyslibQuantumOptics.Eberhard

open MeasureTheory PhyslibQuantumMechanics

noncomputable section

namespace Law

variable (p : Law)

/-- The probabilities given each setting pair form a valid table. -/
theorem valid : Fine.Valid p.cell := ⟨p.nonneg, p.total⟩

/-- The recorded probabilities of misses as well as clicks are
independent of the remote setting. -/
theorem noSignalling : Fine.NoSignalling p.cell := by
  constructor
  · intro x y z a
    cases a
    · have ht := p.total x y
      have hu := p.total x z
      rw [Fintype.sum_bool, p.left] at ht hu
      linarith
    · rw [p.left, p.left]
  · intro x z y b
    cases b
    · have ht := p.total x y
      have hu := p.total z y
      rw [Finset.sum_comm, Fintype.sum_bool, p.right] at ht hu
      linarith
    · rw [p.right, p.right]

/-- The correlation of the signed bits in terms of singles and the coincidence. -/
theorem corr_eq (x y : Bool) :
    Fine.corr p.cell x y = 1 - 2 * p.alice x - 2 * p.bob y + 4 * p.cell x y true true := by
  have ht := p.total x y
  have ha := p.left x y
  have hb := p.right x y
  simp only [Fintype.sum_bool] at ht ha hb
  unfold Fine.corr
  linarith

/-- Relate the signed CHSH combination and the Clauser–Horne expression
for the same records. -/
theorem score_eq : Fine.score p.cell false false = 2 + 4 * p.ch := by
  simp only [Fine.score, Bool.not_false, corr_eq, ch, pairs]
  ring

private theorem product_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (mf : AEStronglyMeasurable f μ) (mg : AEStronglyMeasurable g μ)
    (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine integrable_response (mf.mul mg) fun ω => ?_
  exact ⟨mul_nonneg (hf ω).1 (hg ω).1,
    (mul_le_of_le_one_right (hf ω).1 (hg ω).2).trans (hf ω).2⟩

private theorem response_mem {Ω : Type*} [MeasurableSpace Ω] (A : Fine.Response Ω)
    (x a : Bool) (ω : Ω) : A.mass x a ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨A.nonneg _ _ _, ?_⟩
  rw [← A.total x ω]
  exact Finset.single_le_sum (fun b _ => A.nonneg x b ω) (Finset.mem_univ a)

private theorem of_factorises (h : Fine.Factorises p.cell) : p.IsLocal := by
  obtain ⟨Ω, m, μ, _, A, B, he⟩ := h
  have hi (x y a b : Bool) : Integrable (fun ω => A.mass x a ω * B.mass y b ω) μ :=
    product_integrable (A.measurable _ _).aestronglyMeasurable
      (B.measurable _ _).aestronglyMeasurable (response_mem A _ _) (response_mem B _ _)
  refine ⟨Ω, m, μ, inferInstance, fun x => A.mass x true, fun y => B.mass y true,
    fun x => (A.measurable x true).aestronglyMeasurable,
    fun y => (B.measurable y true).aestronglyMeasurable,
    fun x => response_mem A x true, fun y => response_mem B y true, ?_, ?_,
    fun x y => he x y true true⟩
  · intro x
    rw [← p.left x false, Fintype.sum_bool, he, he,
      ← integral_add (hi x false true true) (hi x false true false)]
    refine integral_congr_ae (ae_of_all μ fun ω => ?_)
    have ht := B.total false ω
    rw [Fintype.sum_bool] at ht
    dsimp only
    rw [← mul_add, ht, mul_one]
  · intro y
    rw [← p.right false y, Fintype.sum_bool, he, he,
      ← integral_add (hi false y true true) (hi false y false true)]
    refine integral_congr_ae (ae_of_all μ fun ω => ?_)
    have ht := A.total false ω
    rw [Fintype.sum_bool] at ht
    dsimp only
    rw [← add_mul, ht, one_mul]

/-- Matching the single and coincidence rates by a common local model
is equivalent to membership in the full binary local polytope. -/
theorem local_iff_polytope : p.IsLocal ↔ p.cell ∈ Fine.localPolytope := by
  refine ⟨?_, fun h => p.of_factorises (Fine.factorises_iff_local.mpr h)⟩
  rintro ⟨Ω, m, μ, _, A, B, ma, mb, ha, hb, sa, sb, sc⟩
  have hm {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : |1 - 2 * z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2]
  refine Fine.local_of_means μ p.valid p.noSignalling (fun x ω => 1 - 2 * A x ω)
    (fun y ω => 1 - 2 * B y ω)
    (fun x => aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul (ma x)))
    (fun y => aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul (mb y)))
    (fun x ω => hm (ha x ω)) (fun y ω => hm (hb y ω)) ?_
  intro x y
  have h₁ : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have h₂ := (integrable_response (ma x) (ha x)).const_mul (2 : ℝ)
  have h₃ := (integrable_response (mb y) (hb y)).const_mul (2 : ℝ)
  have h₄ := (product_integrable (ma x) (mb y) (ha x) (hb y)).const_mul (4 : ℝ)
  have e (ω) : (1 - 2 * A x ω) * (1 - 2 * B y ω) =
      1 - 2 * A x ω - 2 * B y ω + 4 * (A x ω * B y ω) := by ring
  simp_rw [e]
  have ht : Integrable (fun ω => 1 - 2 * A x ω) μ := h₁.sub h₂
  have hu : Integrable (fun ω => 1 - 2 * A x ω - 2 * B y ω) μ := ht.sub h₃
  rw [integral_add hu h₄, integral_sub ht h₃, integral_sub h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, p.corr_eq, sa, sb, sc]
  simp

/-- Fine's theorem for an optical law, including all detector outcomes. -/
theorem local_iff_facets : p.IsLocal ↔ Fine.Facets p.cell := by
  rw [p.local_iff_polytope, Fine.local_iff_joint]
  exact Fine.fine p.valid p.noSignalling

/-! ## The input to the sequential test -/

private def mass (z : CHSH.Record) : ℝ := p.cell z.1.1 z.1.2 z.2.1 z.2.2 / 4

private theorem mass_nonneg (z) : 0 ≤ p.mass z := div_nonneg (p.nonneg ..) (by norm_num)

private theorem mass_total : ∑ z, p.mass z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass, Fintype.sum_prod_type, ← Finset.sum_div, p.total]
  norm_num

private def pmf : PMF CHSH.Record :=
  PMF.ofFintype (fun z => ENNReal.ofReal (p.mass z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => p.mass_nonneg z), p.mass_total,
      ENNReal.ofReal_one])

/-- Recorded settings and both station bits under uniform independent settings. -/
def records : Measure CHSH.Record := p.pmf.toMeasure

/-- The four setting pairs and their outputs have total mass one. -/
instance records_probability : IsProbabilityMeasure p.records :=
  PMF.toMeasure.isProbabilityMeasure p.pmf

/-- One fourth of each conditional probability enters the record law. -/
theorem records_atom (x y a b : Bool) :
    p.records.real {((x,y),a,b)} = p.cell x y a b / 4 := by
  rw [records, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [pmf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.mass_nonneg _)]
  rfl

/-- Expected game score under the optical record law. -/
theorem records_score : (∫ z, CHSH.score z ∂p.records) = p.winProb := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  unfold winProb
  simp only [Fintype.sum_prod_type, p.records_atom, CHSH.score, CHSH.win, smul_eq_mul,
    Finset.sum_div, ite_div, zero_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp_all

end Law

/-- The optical example lies outside the local polytope. -/
theorem example_outside : exampleLaw.cell ∉ Fine.localPolytope :=
  fun h => example_nonlocal (exampleLaw.local_iff_polytope.mpr h)

/-- A product input with independent local detector channels lies inside. -/
theorem product_inside (A B : Counter) : ((source 0).read A B).cell ∈ Fine.localPolytope :=
  (Law.local_iff_polytope _).mp (product_local A B)

end
end PhyslibQuantumOptics.Eberhard
