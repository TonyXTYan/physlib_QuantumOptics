/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.InterfaceAxes

/-!
# A calibrated atom–photon CHSH design

* `source` realises any branching fraction and any overlap of the two
  residual modes, with explicit amplitudes on two orthogonal records.
* `ideal_eq` identifies the balanced, indistinguishable limit with the
  standard quantum circuit at all sixteen cells.
* `robust` gives a win floor for arbitrary residual modes at known
  fidelity and fixed independent readouts.
* `design_win` verifies a concrete imbalanced source with imperfect
  overlap, atomic survival, discrimination, optical loss and background.

These are population predictions per herald. They assume no setting
dependence in heralding or readout calibration.
-/

namespace PhyslibQuantumOptics.Interface

open PhyslibQuantumMechanics AtomicBell Eberhard Real
open scoped ComplexInnerProductSpace

noncomputable section

variable (p r : Set.Icc (0 : ℝ) 1)

/-- Branch zero emits into the first residual mode. -/
def firstMode : EuclideanSpace ℂ (Fin 2) := !₂[(√p.val : ℂ), 0]

/-- Branch one has amplitude overlap r with that mode. -/
def secondMode : EuclideanSpace ℂ (Fin 2) :=
  !₂[(↑(√(1 - p.val) * r.val) : ℂ), ↑(√(1 - p.val) * √(1 - r.val^2))]

theorem populations :
    ‖firstMode p‖^2 = p.val ∧ ‖secondMode p r‖^2 = 1 - p.val := by
  have hr : 0 ≤ 1 - r.val^2 := by nlinarith [r.property.1, r.property.2]
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, firstMode, secondMode, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt p.property.1,
    Real.sq_sqrt (sub_nonneg.mpr p.property.2), Real.sq_sqrt hr]
  ring

theorem cross :
    ⟪firstMode p, secondMode p r⟫ = (↑(√p.val * √(1 - p.val) * r.val) : ℂ) := by
  simp [firstMode, secondMode, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

/-- A concrete realisation, including zero-weight branches. -/
def source : State (EuclideanSpace ℂ (Fin 2)) where
  u := firstMode p
  v := secondMode p r
  total := by rw [(populations p r).1, (populations p r).2]; ring
  aligned := by
    rw [cross, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) r.property.1

theorem contrast :
    (source p r).contrast = 2 * (√p.val * √(1 - p.val) * r.val) := by
  rw [State.contrast, source]
  dsimp only
  rw [cross, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (by positivity) r.property.1

/-- A perfectly efficient optical receiver without background. -/
def perfect : Counter := Counter.clean 1 (by simp)

theorem perfect_eq : receiver perfect = Readout.ideal := by
  unfold receiver perfect Counter.clean Readout.ideal
  congr 1 <;> norm_num [Counter.response, Counter.gain]

/-- Equal branching, no residual record, perfect readouts. -/
def ideal : Fine.Table :=
  standard (source ⟨1 / 2, by constructor <;> norm_num⟩ ⟨1, by simp⟩) .ideal perfect

theorem ideal_eq : ideal = Circuit.ideal := by
  rw [ideal, spin_equivalent _ _ _ (π / 4) (π / 2), perfect_eq, IonBell.ideal]
  rw [contrast, IonBell.contrast, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
  norm_num [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← mul_inv, Real.mul_self_sqrt]

/-- With perfectly legible residual records, even the same readout
and branching ratio give a local table. -/
theorem control (R : Readout) (D : Counter) :
    standard (source p ⟨0, by simp⟩) R D ∈ Fine.localPolytope := by
  apply marked
  simp [source, cross]

/-- A 96% efficient port with one background trigger per thousand
gates on average. -/
def detector : Counter :=
  ⟨96 / 100, 1 / 1000, by constructor <;> norm_num, by constructor <;> norm_num⟩

/-- Use the same 99% atom survival and 98% bright and 1% dark
discrimination calibration as the ion design. -/
theorem robust {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : State H) (hf : 99 / 100 ≤ s.fidelity) :
    81 / 100 ≤ CHSH.Settings.uniform.game (standard s IonBell.readout detector) := by
  have hv : Fine.Valid (standard s IonBell.readout detector) := valid _ _ _ _ _
  rw [CHSH.Settings.uniform_game hv, attained]
  rw [s.fidelity_eq] at hf
  have h : 98 / 100 ≤ s.contrast := by linarith
  have hu : 141 / 100 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hl := mul_le_mul h hu (by norm_num) s.range.1
  rw [offset]
  norm_num [detector, Counter.gain, Readout.offset, Readout.gain,
    IonBell.readout, Readout.impaired, calibrated]
  linarith only [hl]

/-- Branching 45:55 with 99% overlap amplitude. -/
def imbalanced : State (EuclideanSpace ℂ (Fin 2)) :=
  source ⟨45 / 100, by constructor <;> norm_num⟩ ⟨99 / 100, by constructor <;> norm_num⟩

theorem design_fidelity : 99 / 100 ≤ imbalanced.fidelity := by
  rw [State.fidelity_eq, imbalanced, contrast]
  dsimp only
  rw [← Real.sqrt_mul (by norm_num)]
  have h : 497 / 1000 ≤ √((45 / 100 : ℝ) * (1 - 45 / 100)) :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith only [h]

/-- Every emitted pair is scored, including a simultaneous miss. -/
def design : Fine.Table := standard imbalanced IonBell.readout detector

theorem design_valid : Fine.Valid design := valid _ _ _ _ _

theorem design_win : 81 / 100 ≤ CHSH.Settings.uniform.game design :=
  robust _ design_fidelity

end
end PhyslibQuantumOptics.Interface
