/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.HomodyneWeyl
import PhyslibQuantumMechanics.Nonlocality.FineHidden

/-!
# Locality of all binary homodyne binnings on a squeezed pair

Each station uses its own setting and quadrature value to stochastically
assign one of two bits. The same four vacuum coordinates realise all
the incompatible pairs of analogue distributions. Applying local readout
to those coordinates gives a joint extension to four answers.

This includes arbitrary measurable bin boundaries and assigning a fixed
bit on failure. There must be an answer on every trial. Selecting only
pairs with two successful readings is outside the measurement class.
-/

namespace PhyslibQuantumOptics.Homodyne

open PhyslibQuantumMechanics MeasureTheory
noncomputable section

/-- Probability of a reported pair from any family of analogue readings.
Here false is +1, true is −1. Conditional on the two readings, the
readout noises are independent. -/
def binned (ν : Bool → Bool → Measure (ℝ × ℝ)) (L R : Fine.Response ℝ) :
    Fine.Table := fun x y a b => ∫ z, L.mass x a z.1 * R.mass y b z.2 ∂ν x y

/-- The phase in either arm can be chosen freely for each of its settings. -/
def table (r : ℝ) (θ φ : Bool → ℝ) (L R : Fine.Response ℝ) : Fine.Table :=
  binned (fun x y => law r (θ x) (φ y)) L R

variable (r : ℝ) (θ φ : Bool → ℝ) (L R : Fine.Response ℝ)

/-- Every cell follows from a single common sample law independent of
the chosen settings. -/
theorem cell (x y a b : Bool) :
    table r θ φ L R x y a b =
      ∫ z, L.mass x a (left r (θ x) z) * R.mass y b (right r (φ y) z) ∂source := by
  unfold table binned law
  exact integral_map ((left_measurable r (θ x)).prodMk
    (right_measurable r (φ y))).aemeasurable
    (((L.measurable x a).comp measurable_fst).mul
      ((R.measurable y b).comp measurable_snd)).aestronglyMeasurable

private def response (w : Bool → Sample → ℝ) (hw : ∀ x, Measurable (w x))
    (D : Fine.Response ℝ) : Fine.Response Sample where
  mass x a z := D.mass x a (w x z)
  measurable x a := (D.measurable x a).comp (hw x)
  nonneg x a z := D.nonneg x a (w x z)
  total x z := D.total x (w x z)

/-- A single probability distribution over the four local answers exists. -/
theorem joint_answers : Fine.HasJoint (table r θ φ L R) :=
  Fine.joint_of_responses
    (response (fun x => left r (θ x)) (fun x => left_measurable r (θ x)) L)
    (response (fun y => right r (φ y)) (fun y => right_measurable r (φ y)) R)
    source (cell r θ φ L R)

/-- The entire table is in the local polytope for every choice of
squeezing, phases and local probability kernels. -/
theorem local_table : table r θ φ L R ∈ Fine.localPolytope :=
  (joint_answers r θ φ L R).mem_localPolytope

theorem valid : Fine.Valid (table r θ φ L R) :=
  (Fine.local_constraints (local_table r θ φ L R)).1

theorem no_signal : Fine.NoSignalling (table r θ φ L R) :=
  (Fine.local_constraints (local_table r θ φ L R)).2.1

theorem facets : Fine.Facets (table r θ φ L R) :=
  (Fine.local_constraints (local_table r θ φ L R)).2.2

/-- For measured distributions only the four pairwise Weyl calibrations
are needed. No joint law of incompatible quadratures is assumed. -/
theorem local_of_spectrum (ν : Bool → Bool → Measure (ℝ × ℝ))
    [∀ x y, IsFiniteMeasure (ν x y)]
    (h : ∀ x y, Reads r (θ x) (φ y) (ν x y)) :
    binned ν L R ∈ Fine.localPolytope := by
  have hv : ν = fun x y => law r (θ x) (φ y) :=
    funext fun x => funext fun y => reads_iff.mp (h x y)
  rw [hv]
  exact local_table r θ φ L R

/-- Return +1 for a reading at or above the setting's threshold. -/
def threshold (c : Bool → ℝ) : Fine.Response ℝ where
  mass x a z := if c x ≤ z then (if a then 0 else 1) else (if a then 1 else 0)
  measurable x a :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  nonneg x a z := by cases a <;> split <;> simp
  total x z := by by_cases h : c x ≤ z <;> simp [h]

/-- Sign binning with a tie assigned to +1. -/
def signBin := threshold 0

/-- Keep a local bit with probability η, otherwise register −1.
On a double miss the output pair is therefore (−1,−1). -/
def inefficient (η : Bool → Set.Icc (0:ℝ) 1) (D : Fine.Response ℝ) :
    Fine.Response ℝ where
  mass x a z := (η x).val * D.mass x a z + if a then 1 - (η x).val else 0
  measurable x a := (measurable_const.mul (D.measurable x a)).add measurable_const
  nonneg x a z := add_nonneg (mul_nonneg (η x).property.1 (D.nonneg x a z))
    (by split; exact sub_nonneg.mpr (η x).property.2; exact le_rfl)
  total x z := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, D.total]
    simp

/-- A permissible coarse graining assigning +1 to the whole real line. -/
def constant : Fine.Response ℝ where
  mass _ a _ := if a then 0 else 1
  measurable _ _ := measurable_const
  nonneg _ a _ := by cases a <;> simp
  total _ _ := by simp

/-- The class includes the local extremal score even for entangled states. -/
theorem saturated (x y : Bool) : Fine.score (table r θ φ constant constant) x y = 2 := by
  norm_num [Fine.score, Fine.corr, cell, constant]

/-- Exact maximum for each fixed squeezing and each fixed choice of phases
when arbitrary local binnings are allowed. -/
theorem maximum :
    IsGreatest {s : ℝ | ∃ D E : Fine.Response ℝ,
      s = |Fine.score (table r θ φ D E) false false|} 2 := by
  refine ⟨⟨constant, constant, by rw [saturated, abs_of_pos (by norm_num : (0:ℝ) < 2)]⟩, ?_⟩
  rintro _ ⟨D, E, rfl⟩
  exact facets r θ φ D E false false

end
end PhyslibQuantumOptics.Homodyne
