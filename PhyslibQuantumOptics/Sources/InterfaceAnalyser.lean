/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.InterfaceState
import PhyslibQuantumOptics.Sources.PolarisationBell
import PhyslibQuantumMechanics.Nonlocality.IonBell

/-!
# Fluorescence on the atom and counting on the photon

Analyse the spin with a phase and a rotation. On the photon apply a
symmetric retardance, then resolve the resulting Jones components on
rotated axes. The equator has fair singles for any branching ratio.

* `from_ports` derives the recorded law by summing over true ports.
* `local_iff` tests all eight CHSH inequalities for the chosen phases.
* `optimal` maximises the absolute score over equatorial settings for
  gains of the same sign and offsets of the same sign.

Each herald counts. Positive fluorescence and a click in optical port
zero both give false (+1). Optical port zero wins ties. Misses give
true (−1). The two stations act independently given the true ports.
-/

namespace PhyslibQuantumOptics.Interface

open PhyslibQuantumMechanics AtomicBell PhotonCHSH Eberhard Real

noncomputable section

/-- Opposite phases ±β/2, followed by resolution along axes rotated
through half the Bloch angle. -/
def optical (η β : ℝ) : BeamSplitter :=
  cascade (axes (η / 2)) ⟨Circuit.rz (-β)⟩

theorem optical_eq (η β : ℝ) :
    ((optical η β).U : Jones) = Circuit.analyser η β := by
  have h : ((axes (η / 2)).U : Jones) = (Circuit.ry (-η)).val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axes, Circuit.ry, PhyslibAlpha.Qubit.ry, neg_div]
  rw [optical, cascade_matrix, h]
  rfl

/-- Trigger on any count at port zero. A photon arriving at port one
can only trigger this decision through background. -/
def receiver (D : Counter) : Readout :=
  ⟨D.response 1, D.response 0, D.response_mem (by simp), D.response_mem (by simp)⟩

theorem channel (D : Counter) (j b : Bool) :
    (receiver D).channel (Circuit.index j) (Circuit.index b) = D.kernel (!j) (!b) := by
  cases j <;> cases b <;> simp [receiver, Readout.channel, Circuit.index, Counter.kernel]

/-- The other counter may have different efficiency and background.
Sum over its records, retaining a double click as a positive decision
and a double miss as a negative one. -/
theorem both_ports (D E : Counter) (j b : Bool) :
    (∑ c : Bool, ∑ d : Bool, if (!c) = b then D.kernel (!j) c * E.kernel j d else 0) =
      (receiver D).channel (Circuit.index j) (Circuit.index b) := by
  rw [channel]
  have h := E.total j
  rw [Fintype.sum_bool] at h
  cases b <;> simp [← Finset.mul_sum, h]

theorem gain (D : Counter) : (receiver D).gain = D.gain := by
  simp [receiver, Readout.gain, Counter.response]

theorem offset (D : Counter) : (receiver D).offset = 2 * D.bg + D.gain - 1 := by
  simp [receiver, Readout.offset, Counter.response]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (s : State H) (R : Readout) (D : Counter) (A B : Bool → ℝ)

theorem equator (α β : ℝ) (a b : Bool) :
    s.prob (Circuit.analyser (π / 2) α) ((optical (π / 2) β).U : Jones) a b =
      fair (s.contrast * cos (α + β)) (Circuit.index a) (Circuit.index b) := by
  rw [optical_eq, s.probability]
  cases a <;> cases b <;> norm_num [fair, Circuit.index, Circuit.sign]

/-- Full recorded table, taking phases in radians. -/
def table : Fine.Table :=
  recorded R (receiver D) (fun x y => s.contrast * cos (A x + B y))

theorem from_ports (x y a b : Bool) :
    table s R D A B x y a b =
      ∑ i : Bool, ∑ j : Bool,
        s.prob (Circuit.analyser (π / 2) (A x)) ((optical (π / 2) (B y)).U : Jones) i j *
          R.channel (Circuit.index i) (Circuit.index a) * D.kernel (!j) (!b) := by
  simp only [equator, ← channel, table, recorded, observed, Circuit.index, Fin.sum_univ_two,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  ring

theorem valid : Fine.Valid (table s R D A B) := by
  apply recorded_valid
  intro x y
  rw [abs_mul, abs_of_nonneg s.range.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) s.range.2).trans (abs_cos_le_one _)

theorem no_signal : Fine.NoSignalling (table s R D A B) := recorded_noSignalling ..

theorem score :
    Fine.score (table s R D A B) false false =
      2 * R.offset * (receiver D).offset + R.gain * D.gain * s.contrast * phaseScore A B := by
  rw [table, AtomicBell.score, gain]
  unfold phaseScore Bell.bellS
  ring

/-- Spin phases 0, π/2 and optical phases −π/4, π/4. -/
def standard : Fine.Table := table s R D phaseA phaseB

theorem attained :
    Fine.score (standard s R D) false false = 2 * R.offset * (receiver D).offset +
      R.gain * D.gain * s.contrast * (2 * √2) := by
  rw [standard, score, optimal_phase]

theorem optimal (hg : 0 ≤ R.gain * D.gain) (hb : 0 ≤ R.offset * (receiver D).offset) :
    |Fine.score (table s R D A B) false false| ≤ Fine.score (standard s R D) false false := by
  rw [score, attained]
  have hp := mul_nonneg hg s.range.1
  have ho : 0 ≤ 2 * R.offset * (receiver D).offset := by linarith
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg ho, abs_mul, abs_of_nonneg hp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (phase_bound A B) hp) _

/-- The equatorial law only depends on the transverse contrast.
A spin pair of the same contrast gives an identical table. -/
theorem spin_equivalent (θ φ : ℝ) (h : IonBell.contrast θ φ = s.contrast) :
    standard s R D = IonBell.table R (receiver D) θ φ := by
  have hb : phaseB = fun y => -Circuit.bob y := by
    funext y
    cases y <;> simp [phaseB, Circuit.bob, neg_div]
  simp only [standard, table, IonBell.table, IonBell.fringe, h, hb]
  rfl

theorem local_iff :
    standard s R D ∈ Fine.localPolytope ↔
      |R.offset * (receiver D).offset + √2 * R.gain * D.gain * s.contrast| ≤ 1 := by
  have h : IonBell.contrast (π / 4) (arcsin s.contrast) = s.contrast := by
    rw [IonBell.contrast, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two,
      one_mul, sin_arcsin (by linarith [s.range.1]) s.range.2]
  rw [spin_equivalent _ _ _ _ _ h, IonBell.local_iff, gain, h]

/-- Orthogonal residual records erase the interference for any two
readouts. No detection threshold or fair sampling is needed. -/
theorem marked (h : inner ℂ s.u s.v = 0) : standard s R D ∈ Fine.localPolytope := by
  rw [spin_equivalent s R D 0 0 (by simp [IonBell.contrast, State.contrast, h])]
  exact IonBell.no_transfer _ _ _

end
end PhyslibQuantumOptics.Interface
