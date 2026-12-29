/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityProjector
import PhyslibQuantumOptics.Sources.GaussianPair
import PhyslibQuantumMechanics.Nonlocality.Fine

/-!
# CHSH for displaced parity on two squeezed modes

Each station chooses one of two real displacement centres. A perfect
parity measurement gives an even or odd bit on every preparation. The
probability of each pair is the integrated square of the corresponding
joint projection. This includes the vacuum component of the source.
The closed form retains the single-mode biases, which are needed when
a later readout operation is asymmetric.

The vacuum control factorises at arbitrary centres. With zero
displacements, even highly squeezed pairs give a local table.
-/

namespace PhyslibQuantumOptics.CV.Parity

open MeasureTheory PhyslibQuantumMechanics

noncomputable section

variable (r : ℝ) (u v : Bool → ℝ)

/-- Complete conditional law. The two integrations are over position,
while the observed results a and b are the parity bits. -/
def table : Fine.Table := fun x y a b =>
  ∫ s : ℝ, ∫ t : ℝ, (project (psi r) (u x) (v y) a b s t)^2

/-- All sixteen cells follow from the three Gaussian reflection integrals. -/
theorem cell (x y a b : Bool) :
    table r u v x y a b =
      (1 + sign a * marginal r (u x) + sign b * marginal r (v y) +
        sign a * sign b * joint r (u x) (v y)) / 4 :=
  (projected_mass (psi r) (u x) (v y) a b
    ⟨normal_integrable r, normal r⟩
    ⟨left_integrable r (u x), left_overlap r (u x)⟩
    ⟨right_integrable r (v y), right_overlap r (v y)⟩
    ⟨joint_integrable r (u x) (v y), joint_overlap r (u x) (v y)⟩).2

theorem row (x y a : Bool) :
    ∑ b : Bool, table r u v x y a b = (1 + sign a * marginal r (u x)) / 2 := by
  simp only [Fintype.sum_bool, cell, show sign true = -1 from rfl, show sign false = 1 from rfl]
  ring

theorem column (x y b : Bool) :
    ∑ a : Bool, table r u v x y a b = (1 + sign b * marginal r (v y)) / 2 := by
  simp only [Fintype.sum_bool, cell, show sign true = -1 from rfl, show sign false = 1 from rfl]
  ring

/-- Positivity follows from the squared projection, normalisation from
summing the two local parity sectors. -/
theorem valid : Fine.Valid (table r u v) := by
  constructor
  · intro x y a b
    exact integral_nonneg fun s => integral_nonneg fun t => sq_nonneg _
  · intro x y
    simp_rw [row]
    simp [sign]
    ring

theorem no_signal : Fine.NoSignalling (table r u v) := by
  constructor
  · intro x y z a
    rw [row, row]
  · intro x z y b
    rw [column, column]

theorem corr (x y : Bool) :
    Fine.corr (table r u v) x y = joint r (u x) (v y) := by
  simp [Fine.corr, cell, sign]
  ring

theorem score (x y : Bool) :
    Fine.score (table r u v) x y =
      joint r (u x) (v y) + joint r (u x) (v (!y)) +
      joint r (u (!x)) (v y) - joint r (u (!x)) (v (!y)) := by
  simp only [Fine.score, corr]

/-- The four upper CHSH bounds suffice because the Gaussian correlation
is positive and the subtracted term is at most one. -/
theorem local_iff :
    table r u v ∈ Fine.localPolytope ↔ ∀ x y, Fine.score (table r u v) x y ≤ 2 := by
  rw [Fine.mem_localPolytope_iff, and_iff_right (valid _ _ _), and_iff_right (no_signal _ _ _)]
  constructor
  · intro h x y
    exact (le_abs_self _).trans (h x y)
  · intro h x y
    refine abs_le.mpr ⟨?_, h x y⟩
    rw [score]
    linarith [(joint_mem r (u x) (v y)).1, (joint_mem r (u x) (v (!y))).1,
      (joint_mem r (u (!x)) (v y)).1, (joint_mem r (u (!x)) (v (!y))).2]

private theorem vacuum_joint (a b : ℝ) :
    joint 0 a b = Real.exp (-a^2) * Real.exp (-b^2) := by
  simp [joint, quad, A, B, ← Real.exp_add]
  ring

/-- With the pump off, the two parity bits are independent. -/
theorem vacuum_cell (x y a b : Bool) :
    table 0 u v x y a b =
      ((1 + sign a * Real.exp (-(u x)^2)) / 2) *
      ((1 + sign b * Real.exp (-(v y)^2)) / 2) := by
  rw [cell, vacuum_joint]
  simp [marginal, A]
  ring

/-- The product vacuum is local for every choice of displacement centres. -/
theorem vacuum_local : table 0 u v ∈ Fine.localPolytope := by
  have h (t : ℝ) : |Real.exp (-t^2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  refine Fine.mem_localPolytope_iff.mpr ⟨valid .., no_signal .., ?_⟩
  intro x y
  simp only [score, vacuum_joint]
  exact CHSH.abs_chsh_le_two (h _) (h _) (h _) (h _)

/-- With no displacement both modes always have the same parity. -/
theorem centred (x y : Bool) :
    Fine.corr (table r 0 0) x y = 1 := by
  simp [corr, joint, quad]

theorem centred_local : table r 0 0 ∈ Fine.localPolytope := by
  rw [local_iff]
  intro x y
  norm_num [Fine.score, centred]

end
end PhyslibQuantumOptics.CV.Parity
