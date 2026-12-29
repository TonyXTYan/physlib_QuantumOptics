/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PhaseGeometry
import PhyslibQuantumOptics.Sources.ParityPhase

/-!
# Optimal CHSH score for displaced parity

Allow both position and momentum displacements on each arm. Every
finite squeeze gives a strict upper bound. Real displacements alone
approach it, so adding the other quadrature leaves the supremum
unchanged. The result ranges over all squeezes, with the same state
and an ideal parity measurement in each of the four cells.
-/

namespace PhyslibQuantumOptics.CV.Phase
open PhyslibQuantumMechanics Real
open scoped ComplexConjugate
noncomputable section

/-- Rotating one set of centres and counter-rotating the other
preserves every cell, including both marginal biases. -/
theorem rotate (r : ℝ) (u v : Bool → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    table r (fun x => z * u x) (fun y => conj z * v y) = table r u v := by
  funext x y a b
  have hm : z * u x * (conj z * v y) = u x * v y := by
    rw [mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  simp only [cell, marginal, radial, norm_mul, Complex.norm_conj, hz, one_mul, hm]

/-- A strict inequality for all choices of finite parameters, including
reversed signs and every CHSH facet. -/
theorem strict_bound (r : ℝ) (u v : Bool → ℂ) (x y : Bool) :
    |Fine.score (table r u v) x y| < ceiling := by
  rw [score, abs_lt]
  refine ⟨?_, kernel_bound ..⟩
  linarith [ceiling_gt, (joint_mem r (u x) (v y)).1, (joint_mem r (u x) (v (!y))).1,
    (joint_mem r (u (!x)) (v y)).1, (joint_mem r (u (!x)) (v (!y))).2]

/-- Absolute scores for the full family of phase-space settings. -/
def scores : Set ℝ :=
  {s | ∃ (r : ℝ) (u v : Bool → ℂ) (x y : Bool), |Fine.score (table r u v) x y| = s}

/-- Allowing both quadratures leaves the sharp supremum unchanged. -/
theorem supremum : IsLUB scores ceiling := by
  constructor
  · rintro _ ⟨r,u,v,x,y,rfl⟩
    exact (strict_bound r u v x y).le
  intro b hb
  apply Parity.supremum.2
  rintro _ ⟨r,u,v,x,y,rfl⟩
  apply hb
  exact ⟨r,(fun i => (u i : ℂ)),(fun j => (v j : ℂ)),x,y,by rw [real_eq r u v]⟩

/-- The upper endpoint cannot itself be reached by any finite squeeze. -/
theorem unattained : ceiling ∉ scores := by
  rintro ⟨r,u,v,x,y,h⟩
  exact (strict_bound r u v x y).ne h

/-- An enclosure certified by eighth powers. -/
theorem enclosure : 2.32449 < ceiling ∧ ceiling < 2.32450 := by
  have he : ceiling ^ 8 = (8/3)^8 / 3 := by
    unfold ceiling
    rw [mul_pow, ← exp_nat_mul, show (↑(8:ℕ):ℝ) * (-(log 3)/8) = -log 3 by norm_num; ring,
        exp_neg, exp_log (by norm_num)]
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 8 (by linarith [ceiling_gt])
    rw [he]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [he]
    norm_num

end
end PhyslibQuantumOptics.CV.Phase
