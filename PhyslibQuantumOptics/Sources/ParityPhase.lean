/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityBell
import PhyslibQuantumOptics.Sources.PhaseKernel

/-!
# Displaced-parity tables at arbitrary phase-space centres

The two single-mode means depend only on the two radii. The joint
mean also depends on the real part of the product of the complex
centres, which ranges between the negative and positive product of
the radii. Each probability therefore lies between two real-displacement
probabilities obtained from the squared parity projectors.

This comparison is per setting pair. Different pairs may require
different interpolations, so it gives no shared hidden-variable model.
-/

namespace PhyslibQuantumOptics.CV.Phase

open PhyslibQuantumMechanics Set
open Parity (sign)

noncomputable section

variable (r : ℝ) (u v : Bool → ℂ)

/-- Opposite directions of the two phase rotations have no effect
on the joint mean. The phase dependence enters through Re(a b). -/
theorem radial (a b : ℂ) :
    joint r a b = Real.exp (-(A r * (‖a‖^2 + ‖b‖^2)) + 2 * B r * (a*b).re) := by
  simp only [joint, CV.joint, quad, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re]
  congr 1
  ring

private theorem affine {t x y : ℝ} (ht : t ∈ uIcc x y) (k m : ℝ) :
    k + m * t ∈ uIcc (k + m * x) (k + m * y) := by
  rcases le_total 0 m with h | h
  · have hm : Monotone (fun a : ℝ => k + m * a) :=
      fun _ _ ha => add_le_add_right (mul_le_mul_of_nonneg_left ha h) _
    exact hm.mapsTo_uIcc ht
  · have hm : Antitone (fun a : ℝ => k + m * a) :=
      fun _ _ ha => add_le_add_right (mul_le_mul_of_nonpos_left ha h) _
    exact hm.mapsTo_uIcc ht

/-- At fixed radii both extreme correlations are realised on the position axis. -/
theorem joint_between (a b : ℂ) :
    joint r a b ∈ uIcc (CV.joint r ‖a‖ ‖b‖) (CV.joint r ‖a‖ (-‖b‖)) := by
  have h := Complex.abs_re_le_norm (a*b)
  rw [norm_mul, abs_le] at h
  have ht := affine (mem_uIcc_of_ge h.1 h.2) (-(A r * (‖a‖^2 + ‖b‖^2))) (2*B r)
  rw [radial, CV.joint, CV.joint]
  apply Real.exp_monotone.mapsTo_uIcc
  unfold quad
  rw [neg_sq, neg_sub, neg_sub]
  convert ht using 1
  congr 1 <;> ring

/-- Conditional parity probabilities including the two single-mode biases. -/
def table : Fine.Table := fun x y a b =>
  (1 + sign a * marginal r (u x) + sign b * marginal r (v y) +
    sign a * sign b * joint r (u x) (v y)) / 4

theorem cell (x y a b : Bool) :
    table r u v x y a b =
      (1 + sign a * marginal r (u x) + sign b * marginal r (v y) +
        sign a * sign b * joint r (u x) (v y)) / 4 := rfl

/-- Real centres reproduce the integrated real parity projections exactly. -/
theorem real_eq (u v : Bool → ℝ) :
    table r (fun x => (u x : ℂ)) (fun y => (v y : ℂ)) = Parity.table r u v := by
  funext x y a b
  rw [cell, Parity.cell]
  simp [marginal, joint, CV.marginal, CV.joint, quad, sq_abs]

/-- Bracket each cell by two real-centre cells with identical marginals. -/
theorem cell_between (x y a b : Bool) :
    table r u v x y a b ∈
      uIcc (Parity.table r (fun i => ‖u i‖) (fun j => ‖v j‖) x y a b)
        (Parity.table r (fun i => ‖u i‖) (fun j => -‖v j‖) x y a b) := by
  rw [cell, Parity.cell, Parity.cell]
  have hd : Monotone (fun z : ℝ => z / 4) := fun _ _ h =>
    div_le_div_of_nonneg_right h (by norm_num)
  rw [show CV.marginal r (-‖v y‖) = CV.marginal r ‖v y‖ by simp [CV.marginal]]
  exact hd.mapsTo_uIcc (affine (joint_between r (u x) (v y)) _ _)

theorem row (x y a : Bool) :
    ∑ b : Bool, table r u v x y a b = (1 + sign a * marginal r (u x)) / 2 := by
  simp only [Fintype.sum_bool, cell, show sign true = -1 from rfl, show sign false = 1 from rfl]
  ring

theorem column (x y b : Bool) :
    ∑ a : Bool, table r u v x y a b = (1 + sign b * marginal r (v y)) / 2 := by
  simp only [Fintype.sum_bool, cell, show sign true = -1 from rfl, show sign false = 1 from rfl]
  ring

theorem valid : Fine.Valid (table r u v) := by
  constructor
  · intro x y a b
    exact le_trans (le_min ((Parity.valid _ _ _).1 _ _ _ _) ((Parity.valid _ _ _).1 _ _ _ _))
      (cell_between r u v x y a b).1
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

/-- Without squeezing the phases are irrelevant and all four settings
can be modelled by the real vacuum at the same radii. -/
theorem vacuum_local : table 0 u v ∈ Fine.localPolytope := by
  have ht : table 0 u v = Parity.table 0 (fun i => ‖u i‖) (fun j => ‖v j‖) := by
    funext x y a b
    rw [cell, Parity.cell, radial]
    simp [marginal, CV.joint, quad, B]
  rw [ht]
  exact Parity.vacuum_local _ _

end
end PhyslibQuantumOptics.CV.Phase
