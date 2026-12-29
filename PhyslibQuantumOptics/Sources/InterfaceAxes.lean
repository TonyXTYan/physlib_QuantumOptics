/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.InterfaceAnalyser
import PhyslibQuantumMechanics.Nonlocality.SpinTensor

/-!
# Arbitrary spin axes and photon polarisations

With ideal readout the Z correlation is one even when a residual mode
partially distinguishes the two branches. Transverse coherence need not
exceed the equatorial threshold for violation. A pair of tilted optical
axes makes use of the Z correlation as well.

* `State.tilted_score` evaluates these settings.
* `State.maximum` proves optimality over every pair of angles on each
  side, with no purity assumption on the reduced two-qubit state.
* `State.violation_iff` tests existence of a violation by the fidelity
  after phase compensation.
* `State.all_local_iff` identifies exactly the sources for which all
  such experiments give local tables.

The optimum is for the emitted pair before either readout channel.
It does not optimise in the presence of loss or background counts.
-/

namespace PhyslibQuantumOptics.Interface.State

open PhyslibQuantumMechanics Real InnerProductSpace PhotonCHSH
open TwoQubit (Tensor Axis frame squaredGain length_sq)

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (s : State H) (θ α η β : Bool → ℝ)

/-- Count both ports of each perfect analyser on every emission. -/
def settings : Fine.Table := fun x y a b =>
  s.prob (Circuit.analyser (θ x) (α x)) ((optical (η y) (β y)).U : Jones) a b

theorem valid : Fine.Valid (s.settings θ α η β) := by
  constructor
  · exact fun _ _ _ _ => sq_nonneg _
  · intro x y
    simp [settings, optical_eq, probability, Circuit.sign]
    ring

theorem no_signal : Fine.NoSignalling (s.settings θ α η β) := by
  constructor
  · intro x y z a
    simp [settings, optical_eq, probability, Circuit.sign]
    ring
  · intro x z y b
    cases b <;> simp [settings, optical_eq, probability, Circuit.sign] <;> ring

theorem corr (x y : Bool) :
    Fine.corr (s.settings θ α η β) x y =
      cos (θ x) * cos (η y) +
        s.contrast * sin (θ x) * sin (η y) * cos (α x + β y) := by
  simp [Fine.corr, settings, optical_eq, probability, Circuit.sign]
  ring

/-- Measure Z or X on the atom. Tilt the Jones analyser by opposite
angles from Z, according to the transverse coherence. -/
def tilted : Fine.Table :=
  s.settings Circuit.alice 0 (fun y => if y then -arctan s.contrast else arctan s.contrast) 0

theorem tilted_score :
    Fine.score s.tilted false false = 2 * √(1 + s.contrast^2) := by
  simp [tilted, Fine.score, corr, Circuit.alice, cos_arctan, sin_arctan]
  have hp : 0 < 1 + s.contrast^2 := by positivity
  field_simp
  nlinarith only [Real.sq_sqrt hp.le]

/-- The same residual mode can reduce both transverse components but
leaves the correlation of the branch labels untouched. -/
def tensor : Tensor where
  toFun b := !₂[s.contrast * b 0, -s.contrast * b 1, b 2]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring

theorem tensor_corr (x y : Bool) :
    Fine.corr (s.settings θ α η β) x y =
      ⟪SpinBell.axis (θ x) (α x), s.tensor (SpinBell.axis (η y) (β y))⟫_ℝ := by
  rw [corr, EuclideanSpace.inner_eq_star_dotProduct]
  simp [tensor, SpinBell.axis, dotProduct, Fin.sum_univ_three, cos_add]
  ring

private theorem plane :
    squaredGain s.tensor 0 + squaredGain s.tensor 1 ≤ 1 + s.contrast^2 := by
  let z : Axis := !₂[0,0,1]
  have h (i : Fin 3) : squaredGain s.tensor i =
      s.contrast^2 + (1 - s.contrast^2) * ⟪z, frame s.tensor i⟫_ℝ^2 := by
    have he := length_sq (frame s.tensor i)
    rw [(frame _).orthonormal.1, one_pow] at he
    rw [TwoQubit.gain_eq, length_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [tensor, z, dotProduct, Fin.sum_univ_three] at he ⊢
    linear_combination -s.contrast^2 * he
  have hp := (frame s.tensor).sum_inner_mul_inner z z
  simp_rw [real_inner_comm z (frame _ _)] at hp
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq, length_sq] at hp
  have hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by simp [z]
  have hc : 0 ≤ 1 - s.contrast^2 := by nlinarith [s.range.1, s.range.2]
  rw [h, h]
  have hu : ⟪z, frame s.tensor 0⟫_ℝ^2 + ⟪z, frame s.tensor 1⟫_ℝ^2 ≤ 1 := by
    nlinarith only [hp, hz, sq_nonneg ⟪z, frame s.tensor 2⟫_ℝ]
  linarith only [mul_le_mul_of_nonneg_left hu hc]

/-- Bound the absolute score of any actual spin and optical settings. -/
theorem bound :
    |Fine.score (s.settings θ α η β) false false| ≤ 2 * √(1 + s.contrast^2) := by
  simp only [Fine.score, tensor_corr, Bool.not_false]
  exact (TwoQubit.score_le s.tensor (SpinBell.axis_unit _ _) (SpinBell.axis_unit _ _)
    (SpinBell.axis_unit _ _) (SpinBell.axis_unit _ _)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt s.plane) (by norm_num))

/-- The exact ideal projective optimum, attained by the tilted table. -/
theorem maximum :
    IsGreatest {S | ∃ θ α η β, |Fine.score (s.settings θ α η β) false false| = S}
      (2 * √(1 + s.contrast^2)) := by
  constructor
  · refine ⟨Circuit.alice, 0, fun y => if y then -arctan s.contrast else arctan s.contrast, 0, ?_⟩
    change |Fine.score s.tilted false false| = _
    rw [tilted_score, abs_of_nonneg (by positivity)]
  · rintro _ ⟨θ, α, η, β, rfl⟩
    exact s.bound θ α η β

/-- Any nonzero residual coherence suffices with ideal projective
measurements. At zero coherence the best possible score is two. -/
theorem violation_iff :
    (∃ θ α η β, 2 < |Fine.score (s.settings θ α η β) false false|) ↔ 1 / 2 < s.fidelity := by
  rw [fidelity_eq]
  constructor
  · rintro ⟨θ, α, η, β, h⟩
    have hu := h.trans_le (s.bound θ α η β)
    have hp : 1 < √(1 + s.contrast^2) := by linarith
    have hs := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mp hp
    nlinarith [s.range.1]
  · intro h
    obtain ⟨θ, α, η, β, he⟩ := s.maximum.1
    refine ⟨θ, α, η, β, ?_⟩
    rw [he]
    have hs : 1 < √(1 + s.contrast^2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_pos_of_pos (by linarith : 0 < s.contrast)])
    linarith

/-- Locality for every choice of two projective axes per side is
equivalent to orthogonal residual records, including an absent branch.
Here each setting pair has perfect readout. -/
theorem all_local_iff :
    (∀ θ α η β, s.settings θ α η β ∈ Fine.localPolytope) ↔ inner ℂ s.u s.v = 0 := by
  constructor
  · intro hl
    by_contra hn
    have hf : 1 / 2 < s.fidelity := by
      rw [fidelity_eq, contrast]
      linarith [norm_pos_iff.mpr hn]
    obtain ⟨θ, α, η, β, h⟩ := s.violation_iff.mpr hf
    exact h.not_ge ((Fine.local_constraints (hl θ α η β)).2.2 false false)
  · intro h θ α η β
    apply Fine.mem_localPolytope_iff.mpr
    refine ⟨s.valid .., s.no_signal .., ?_⟩
    intro x y
    let swap (i j : Bool) := if j then !i else i
    have hu := s.bound (θ ∘ swap x) (α ∘ swap x) (η ∘ swap y) (β ∘ swap y)
    simpa [Fine.score, corr, swap, contrast, h] using hu

end
end PhyslibQuantumOptics.Interface.State
