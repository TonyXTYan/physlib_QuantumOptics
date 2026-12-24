/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Mode overlap and the Cauchy–Schwarz equality case

Two conventions, both provided:

* `overlap a b = ⟪a, b⟫ / (‖a‖ ‖b‖)`, i.e. `⟨a|b⟩ / (‖a‖ ‖b‖)` in bra–ket notation. This is the
  canonical one: it follows Mathlib's inner product (conjugate-linear in the first slot), and all
  downstream results are stated with it.
* `overlapRev a b = overlap b a = ⟨b|a⟩ / (‖a‖ ‖b‖)`, the projection of `a` onto `b`
  (`𝒪 = ⟨Φ₂|Φ₁⟩` for `overlapRev Φ₁ Φ₂`). `overlapRev_apply` (simp) rewrites it to `overlap`.

The two are complex conjugates (`overlap_comm`, `overlapRev_eq_conj`), so they have the same modulus
(`norm_overlap_comm`, `norm_overlapRev`) and every `|𝒪|` result holds for either.

* `norm_overlap_le_one` : `|𝒪| ≤ 1`.
* `norm_overlap_eq_one_iff` : `|𝒪| = 1` iff the amplitudes are nonzero and proportional.
* `norm_inner_eq_one_iff_eq_phase_smul` : for unit vectors, `|⟪u, v⟫| = 1` iff `v = e^{iθ} u`.

Both are `0` if either amplitude is `0`. All results here are fully proved (no `sorry`, no extra
axioms) and are general enough to upstream to Physlib.
-/

open scoped ComplexInnerProductSpace
open ComplexConjugate

namespace PhyslibQuantumOptics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalised overlap `⟨a|b⟩ / (‖a‖ ‖b‖) = ⟪a, b⟫ / (‖a‖ ‖b‖)` of two amplitudes. -/
noncomputable def overlap (a b : H) : ℂ := ⟪a, b⟫ / (‖a‖ * ‖b‖)

/-- The reversed convention `⟨b|a⟩ / (‖a‖ ‖b‖)`, the projection of `a` onto `b`. -/
noncomputable def overlapRev (a b : H) : ℂ := overlap b a

@[simp] theorem overlapRev_apply (a b : H) : overlapRev a b = overlap b a := rfl

/-- Swapping the arguments conjugates the overlap. -/
theorem overlap_comm (a b : H) : overlap b a = conj (overlap a b) := by
  simp only [overlap, map_div₀, inner_conj_symm, map_mul, Complex.conj_ofReal]
  ring

theorem overlapRev_eq_conj (a b : H) : overlapRev a b = conj (overlap a b) := overlap_comm a b

theorem norm_overlap_comm (a b : H) : ‖overlap b a‖ = ‖overlap a b‖ := by
  rw [overlap_comm, Complex.norm_conj]

theorem norm_overlapRev (a b : H) : ‖overlapRev a b‖ = ‖overlap a b‖ := norm_overlap_comm a b

theorem norm_overlap_le_one (a b : H) : ‖overlap a b‖ ≤ 1 := by
  unfold overlap
  rw [norm_div]
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  rcases eq_or_ne b 0 with h' | h'
  · simp [h']
  have hpos : 0 < ‖((‖a‖ * ‖b‖ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_pos.2 (mul_ne_zero (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h'))
  rw [div_le_one (by exact_mod_cast hpos)]
  have := norm_inner_le_norm (𝕜 := ℂ) a b
  push_cast at hpos ⊢
  simpa [Complex.norm_real, abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))] using this

/-- Equality case of Cauchy–Schwarz: unit-modulus overlap iff the amplitudes are proportional. -/
theorem norm_overlap_eq_one_iff (a b : H) :
    ‖overlap a b‖ = 1 ↔ a ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ b = c • a :=
  norm_inner_div_norm_mul_norm_eq_one_iff a b

/-- If `b` is never a multiple of `a` then the overlap is strictly below one. -/
theorem norm_overlap_lt_one_of_not_proportional {a b : H}
    (h : ∀ c : ℂ, b ≠ c • a) : ‖overlap a b‖ < 1 := by
  refine lt_of_le_of_ne (norm_overlap_le_one a b) fun h1 => ?_
  obtain ⟨-, c, -, hc⟩ := (norm_overlap_eq_one_iff a b).1 h1
  exact h c hc

theorem norm_overlapRev_le_one (a b : H) : ‖overlapRev a b‖ ≤ 1 := by
  rw [norm_overlapRev]; exact norm_overlap_le_one a b

theorem norm_overlapRev_eq_one_iff (a b : H) :
    ‖overlapRev a b‖ = 1 ↔ a ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ b = c • a := by
  rw [norm_overlapRev]; exact norm_overlap_eq_one_iff a b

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
