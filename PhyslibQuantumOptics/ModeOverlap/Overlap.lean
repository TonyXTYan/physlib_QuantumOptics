/-
Copyright (c) 2026 Tony Yan. All rights reserved.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Mode overlap and the Cauchy–Schwarz equality case

`overlap Φ₁ Φ₂ = ⟪Φ₂, Φ₁⟫ / (‖Φ₂‖ ‖Φ₁‖)` is the normalised overlap of two
amplitudes (unnormalised vectors of a complex inner product space), e.g. two biphoton states.

* `norm_overlap_le_one` : `|𝒪| ≤ 1`.
* `norm_overlap_eq_one_iff` : `|𝒪| = 1` iff the amplitudes are nonzero and proportional.
* `norm_inner_eq_one_iff_eq_phase_smul` : for unit vectors, `|⟪u, v⟫| = 1` iff `v = e^{iθ} u`.

All results here are fully proved (no `sorry`, no extra axioms) and are general
enough to upstream to Physlib.
-/

open scoped ComplexInnerProductSpace

namespace PhyslibQuantumOptics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalised overlap `⟪Φ₂, Φ₁⟫ / (‖Φ₂‖ ‖Φ₁‖)` of two amplitudes. It is `0` if either is `0`. -/
noncomputable def overlap (Φ₁ Φ₂ : H) : ℂ := ⟪Φ₂, Φ₁⟫ / (‖Φ₂‖ * ‖Φ₁‖)

theorem norm_overlap_le_one (Φ₁ Φ₂ : H) : ‖overlap Φ₁ Φ₂‖ ≤ 1 := by
  unfold overlap
  rw [norm_div]
  rcases eq_or_ne Φ₁ 0 with h | h
  · simp [h]
  rcases eq_or_ne Φ₂ 0 with h' | h'
  · simp [h']
  have hpos : 0 < ‖((‖Φ₂‖ * ‖Φ₁‖ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_pos.2 (mul_ne_zero (norm_ne_zero_iff.2 h') (norm_ne_zero_iff.2 h))
  rw [div_le_one (by exact_mod_cast hpos)]
  have := norm_inner_le_norm (𝕜 := ℂ) Φ₂ Φ₁
  push_cast at hpos ⊢
  simpa [Complex.norm_real, abs_of_nonneg (mul_nonneg (norm_nonneg Φ₂) (norm_nonneg Φ₁))] using this

/-- Equality case of Cauchy–Schwarz: unit-modulus overlap iff the amplitudes are proportional. -/
theorem norm_overlap_eq_one_iff (Φ₁ Φ₂ : H) :
    ‖overlap Φ₁ Φ₂‖ = 1 ↔ Φ₂ ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ Φ₁ = c • Φ₂ :=
  norm_inner_div_norm_mul_norm_eq_one_iff Φ₂ Φ₁

/-- If `Φ₁` is never a multiple of `Φ₂` then the overlap is strictly below one. -/
theorem norm_overlap_lt_one_of_not_proportional {Φ₁ Φ₂ : H}
    (h : ∀ c : ℂ, Φ₁ ≠ c • Φ₂) : ‖overlap Φ₁ Φ₂‖ < 1 := by
  refine lt_of_le_of_ne (norm_overlap_le_one Φ₁ Φ₂) fun h1 => ?_
  obtain ⟨-, c, -, hc⟩ := (norm_overlap_eq_one_iff Φ₁ Φ₂).1 h1
  exact h c hc

/-- Unit vectors: `|⟪u, v⟫| = 1` iff `v` is `u` times a phase. -/
theorem norm_inner_eq_one_iff_eq_phase_smul {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, v⟫‖ = 1 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  constructor
  · intro h
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hu0 hv0).1 (by rw [h, hu, hv, one_mul])
    refine ⟨r, ?_, hr⟩
    have := congrArg norm hr
    rwa [norm_smul, hu, hv, mul_one, eq_comm] at this
  · rintro ⟨c, hc, rfl⟩
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu, norm_mul, hc]
    simp

end PhyslibQuantumOptics
