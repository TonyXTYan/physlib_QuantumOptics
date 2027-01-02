/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ReferenceBell
import PhyslibQuantumMechanics.Nonlocality.ActivationScore

/-!
# CHSH with a finite shared phase reference

The optimum is over the polar angles of `Reference.test` at fixed
reference phases. It need not bound other number-conserving POVMs.
The longitudinal correlation stays perfect, so any nonzero transverse
contrast suffices for violation at ideal readout.
-/

namespace PhyslibQuantumOptics.Reference

open PhyslibQuantumMechanics Real Filter
open scoped Topology

noncomputable section

variable (N M : ℕ) (φ ψ : ℝ) (A B : Bool → ℝ)

theorem visibility_range : visibility N ∈ Set.Ico (0 : ℝ) 1 := by
  unfold visibility
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem contrast_bound : |contrast N M φ ψ| < 1 := by
  rw [contrast, abs_mul, abs_of_nonneg (mul_nonneg (visibility_range N).1
    (visibility_range M).1)]
  exact (mul_le_of_le_one_right (mul_nonneg (visibility_range N).1 (visibility_range M).1)
    (abs_cos_le_one _)).trans_lt <|
    (mul_le_of_le_one_right (visibility_range N).1 (visibility_range M).2.le).trans_lt
      (visibility_range N).2

/-- Equivalent table with unit weight and signed transverse contrast. -/
theorem table_eq :
    table N M φ ψ A B = Activation.table 1 (contrast N M φ ψ) A 0 B 0 := by
  funext x y a b
  simp [probability, Activation.table, Activation.middle, Activation.fringe]

theorem valid : Fine.Valid (table N M φ ψ A B) := by
  rw [table_eq]
  exact Activation.valid ⟨zero_le_one, le_rfl⟩ (contrast_bound ..).le ..

theorem marginals (x y a : Bool) :
    (∑ b, table N M φ ψ A B x y a b) = 1/2 ∧
    (∑ b, table N M φ ψ A B x y b a) = 1/2 := by
  rw [table_eq]
  simpa only [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ite_self] using
    Activation.marginals 1 (contrast N M φ ψ) A 0 B 0 x y a

theorem no_signal : Fine.NoSignalling (table N M φ ψ A B) := by
  rw [table_eq]
  exact Activation.noSignalling ..

theorem corr (x y : Bool) :
    Fine.corr (table N M φ ψ A B) x y =
      cos (A x) * cos (B y) + contrast N M φ ψ * sin (A x) * sin (B y) := by
  simp [table_eq, Activation.corr, Activation.fringe]

/-- Alice measures Z and X. Bob tilts either way by arctan of the
signed contrast, with the signal labels reversed as in `test`. -/
def tilted : Fine.Table :=
  table N M φ ψ Circuit.alice (Activation.tilt (contrast N M φ ψ))

theorem tilted_score :
    Fine.score (tilted N M φ ψ) false false = 2 * √(1 + contrast N M φ ψ ^ 2) := by
  simp [tilted, table_eq, Activation.tuned_score]

/-- Every facet and all polar angles obey the same bound. -/
theorem bound (x y : Bool) :
    |Fine.score (table N M φ ψ A B) x y| ≤ 2 * √(1 + contrast N M φ ψ ^ 2) := by
  rw [table_eq]
  simpa using Activation.score_le ⟨zero_le_one, le_rfl⟩
    (contrast_bound N M φ ψ).le A 0 B 0 x y

/-- The exact maximum for this family of analysers at fixed phases. -/
theorem maximum :
    IsGreatest {s | ∃ A B, |Fine.score (table N M φ ψ A B) false false| = s}
      (2 * √(1 + contrast N M φ ψ ^ 2)) := by
  constructor
  · refine ⟨Circuit.alice, Activation.tilt (contrast N M φ ψ), ?_⟩
    change |Fine.score (tilted N M φ ψ) false false| = _
    rw [tilted_score, abs_of_nonneg (by positivity)]
  · rintro _ ⟨A,B,rfl⟩
    exact bound ..

theorem tilted_violation_iff :
    2 < Fine.score (tilted N M φ ψ) false false ↔
      N ≠ 0 ∧ M ≠ 0 ∧ cos (φ - ψ) ≠ 0 := by
  rw [tilted, table_eq, Activation.tuned_violation_iff ⟨zero_le_one, le_rfl⟩]
  simp [contrast, visibility, mul_eq_zero, div_eq_zero_iff, not_or, and_assoc,
    show (N : ℝ) + 1 ≠ 0 by positivity, show (M : ℝ) + 1 ≠ 0 by positivity]

/-- A missing reference or a phase difference in quadrature removes
all interference accessible to the fixed real measurement planes. -/
theorem all_local_iff :
    (∀ A B, table N M φ ψ A B ∈ Fine.localPolytope) ↔
      N = 0 ∨ M = 0 ∨ cos (φ - ψ) = 0 := by
  constructor
  · intro h
    by_contra! hn
    have hs := (tilted_violation_iff N M φ ψ).mpr hn
    exact hs.not_ge ((le_abs_self _).trans
      ((Fine.local_constraints (h Circuit.alice (Activation.tilt (contrast N M φ ψ)))).2.2
        false false))
  · intro h A B
    rw [table_eq]
    apply Activation.local_of_zero ⟨zero_le_one, le_rfl⟩ (contrast_bound ..).le
    rcases h with h | h | h <;> simp [contrast, visibility, h]

/-- Each reference occupies just ten levels, zero through nine.
The common absolute phase is arbitrary. -/
theorem nine :
    257/100 < Fine.score (tilted 9 9 φ φ) false false := by
  rw [tilted_score]
  have h : 257/200 < √(1 + contrast 9 9 φ φ ^ 2) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num [contrast, visibility]
  linarith

/-- At finite cut-offs even the best real-plane score is strictly
below the Tsirelson bound. -/
theorem strict (x y : Bool) :
    |Fine.score (table N M φ ψ A B) x y| < 2 * √2 := by
  apply (bound ..).trans_lt
  gcongr
  have h := (sq_lt_sq.mpr (show |contrast N M φ ψ| < |(1:ℝ)| by
    simpa using contrast_bound N M φ ψ))
  linarith

/-- Equal, aligned references recover the Tsirelson score in the limit. -/
theorem aligned_limit :
    Tendsto (fun n => Fine.score (tilted n n φ φ) false false) atTop (𝓝 (2 * √2)) := by
  have hv : Tendsto visibility atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have h := (((hv.mul hv).pow 2).const_add 1).sqrt.const_mul 2
  simpa [tilted_score, contrast, show (1 : ℝ) + 1 = 2 by norm_num] using h

end
end PhyslibQuantumOptics.Reference
