/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.RemoteSplitter
import PhyslibQuantumMechanics.Nonlocality.AtomicBell

/-!
# Remote-spin signal and packet mismatch

The atom and field measurements act on separate factors. Contracting
the atomic amplitudes first is a calculation of their joint law. The
optical herald occurs before either atomic basis is chosen.

* `spin_joint` derives arbitrary-axis probabilities and `quarter`
  sums all four atomic outcomes to obtain the probability of a flag.
* `signal_fidelity` gives the conditional overlap with Φ⁺.
* `realise` constructs normalised two-mode wave packets for every
  allowed squared overlap, including the two endpoints.
-/

namespace PhyslibQuantumOptics.Remote

open PhyslibQuantumMechanics Circuit Bragg Real
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℂ ι)

/-- Joint weight for a remote spin outcome and an accepted central
coincidence. The atom rotations do not depend on the unresolved modes. -/
def spin (U V : Gate) (a b : Bool) : ℝ :=
  weight f g (U (index a) 0 * V (index b) 0) (U (index a) 1 * V (index b) 1)

theorem projected (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (U V : Gate) (a b : Bool) :
    spin f g U V a b =
      ((row U a).d₀ * (row V b).d₀ + (row U a).d₁ * (row V b).d₁ +
        2 * overlapSq f g * ((row U a).cross * (row V b).cross).re) / 8 := by
  rw [spin, joint f g hf hg]
  simp only [row, map_mul, mul_mul_mul_comm (U _ 0) (V _ 0)]

/-- The accepted state retains its Z correlation. The squared mode
overlap controls the transverse part only. -/
theorem spin_joint (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (θ p η q : ℝ) (a b : Bool) :
    spin f g (analyser θ p) (analyser η q) a b =
      (1 + sign a * sign b * (cos θ * cos η +
        overlapSq f g * sin θ * sin η * cos (p + q))) / 16 := by
  rw [projected f g hf hg, row_analyser, row_analyser]
  dsimp only
  rw [mul_mul_mul_comm _ (ph p), ← ph_add, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, ph_re]
  ring

/-- All atomic outcomes sum to the same herald probability, regardless
of mismatch and the later choices of analysers. -/
theorem quarter (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (θ p η q : ℝ) :
    (∑ a, ∑ b, spin f g (analyser θ p) (analyser η q) a b) = 1/4 := by
  simp only [Fintype.sum_bool, spin_joint f g hf hg, sign, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Conditional probability to pass the Φ⁺ test given a genuine herald. -/
theorem signal_fidelity (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    let s := (↑(√2 / 2 : ℝ) : ℂ)
    weight f g s s / (1/4) = (1 + overlapSq f g) / 2 := by
  intro s
  rw [show weight f g s s = _ from bell_weight f g hf hg]
  ring

/-- Restriction to equatorial spins, with no latent spin output rejected. -/
theorem equator (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (p q : ℝ) (a b : Bool) :
    spin f g (analyser (π / 2) p) (analyser (π / 2) q) a b / (1/4) =
      AtomicBell.fair (overlapSq f g * cos (p + q)) (index a) (index b) := by
  rw [spin_joint f g hf hg]
  cases a <;> cases b <;> norm_num [AtomicBell.fair, index, sign] <;> ring

theorem overlap_mem (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    overlapSq f g ∈ Set.Icc (0:ℝ) 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) f g
  rw [hf, hg, one_mul] at h
  exact ⟨sq_nonneg _, by simpa only [overlapSq, one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- A basis of two orthogonal modes suffices to realise any mismatch. -/
theorem realise (m : Set.Icc (0 : ℝ) 1) :
    ∃ f g : EuclideanSpace ℂ (Fin 2), ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ overlapSq f g = m.val := by
  let x : ℂ := ↑(√m.val : ℝ)
  let y : ℂ := ↑(√(1 - m.val) : ℝ)
  have hx : ‖x‖ ^ 2 = m.val := by
    simp [x, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt m.property.1]
  have hy : ‖y‖ ^ 2 = 1 - m.val := by
    simp [y, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt (sub_nonneg.mpr m.property.2)]
  refine ⟨!₂[1,0], !₂[x,y], ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx, hy]
  · simp [overlapSq, PiLp.inner_apply, Fin.sum_univ_two, hx]

end
end PhyslibQuantumOptics.Remote
