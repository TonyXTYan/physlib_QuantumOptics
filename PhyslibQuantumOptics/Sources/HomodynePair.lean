/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Joint quadrature law in two-mode squeezing

The four vacuum coordinates are independent, normal with variance 1/2.
The real squeeze mixes positions with a positive sign and momenta with
a negative sign. Each homodyne station rotates its own pair locally.

`spectrum` computes the joint characteristic function at all frequencies.
`law_unique` identifies any pair law with that spectrum. One common
probability space therefore suffices for all local oscillator phases.
-/

namespace PhyslibQuantumOptics.Homodyne

open MeasureTheory ProbabilityTheory CV
open scoped NNReal
noncomputable section

/-- Vacuum positions followed by vacuum momenta. -/
abbrev Sample := (ℝ × ℝ) × (ℝ × ℝ)

/-- One real coordinate of the vacuum. -/
def vacuum : Measure ℝ := gaussianReal 0 (1/2)

instance : IsProbabilityMeasure vacuum := by unfold vacuum; infer_instance

/-- Draw once before the choice of phases. -/
def source : Measure Sample := (vacuum.prod vacuum).prod (vacuum.prod vacuum)

instance : IsProbabilityMeasure source := by unfold source; infer_instance

/-- The left position and momentum after squeezing, rotated through θ. -/
def left (r θ : ℝ) (z : Sample) : ℝ :=
  Real.cos θ * (Real.cosh r * z.1.1 + Real.sinh r * z.1.2) +
  Real.sin θ * (Real.cosh r * z.2.1 - Real.sinh r * z.2.2)

/-- The right station reads only its own mode at phase φ. -/
def right (r φ : ℝ) (z : Sample) : ℝ :=
  Real.cos φ * (Real.cosh r * z.1.2 + Real.sinh r * z.1.1) +
  Real.sin φ * (Real.cosh r * z.2.2 - Real.sinh r * z.2.1)

theorem left_measurable (r θ : ℝ) : Measurable (left r θ) := by
  unfold left
  fun_prop

theorem right_measurable (r φ : ℝ) : Measurable (right r φ) := by
  unfold right
  fun_prop

/-- Joint probability law of the two analogue readings. -/
def law (r θ φ : ℝ) : Measure (ℝ × ℝ) :=
  source.map fun z => (left r θ z, right r φ z)

instance (r θ φ : ℝ) : IsProbabilityMeasure (law r θ φ) :=
  (Measure.isProbabilityMeasure_map_iff ((left_measurable r θ).prodMk
    (right_measurable r φ)).aemeasurable).2 inferInstance

/-- Two real frequencies in the characteristic function. -/
def transform (ν : Measure (ℝ × ℝ)) (t s : ℝ) : ℂ :=
  ∫ z, Complex.exp ((↑(t*z.1 + s*z.2) : ℂ) * Complex.I) ∂ν

private theorem vacuum_transform (t : ℝ) :
    (∫ x : ℝ, Complex.exp ((↑(t*x) : ℂ) * Complex.I) ∂vacuum)
      = (Real.exp (-t^2/4) : ℂ) := by
  simp only [Complex.ofReal_mul, ← charFun_apply_real, vacuum, charFun_gaussianReal,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem four (a b c d : ℝ) :
    (∫ z, Complex.exp ((↑(a*z.1.1 + b*z.1.2 + (c*z.2.1 + d*z.2.2)) : ℂ) * Complex.I) ∂source) =
      (Real.exp (-(a^2 + b^2 + c^2 + d^2)/4) : ℂ) := by
  simp only [source, Complex.ofReal_add, add_mul, Complex.exp_add]
  let f (t x : ℝ) := Complex.exp ((↑(t*x) : ℂ) * Complex.I)
  let g (t s : ℝ) (p : ℝ × ℝ) := f t p.1 * f s p.2
  rw [integral_prod_mul (g a b) (g c d)]
  dsimp only [g]
  rw [integral_prod_mul (f a) (f b), integral_prod_mul (f c) (f d)]
  dsimp only [f]
  simp only [vacuum_transform, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private theorem frequency_sq (r θ φ t s : ℝ) :
    (t * Real.cos θ * Real.cosh r + s * Real.cos φ * Real.sinh r)^2 +
    (t * Real.cos θ * Real.sinh r + s * Real.cos φ * Real.cosh r)^2 +
    (t * Real.sin θ * Real.cosh r - s * Real.sin φ * Real.sinh r)^2 +
    (s * Real.sin φ * Real.cosh r - t * Real.sin θ * Real.sinh r)^2 =
    A r * (t^2 + s^2) + 2 * B r * Real.cos (θ+φ) * t * s := by
  rw [A, B, Real.cosh_two_mul, Real.sinh_two_mul, Real.cos_add]
  linear_combination
    (Real.cosh r ^ 2 + Real.sinh r ^ 2) * t^2 * Real.cos_sq_add_sin_sq θ +
    (Real.cosh r ^ 2 + Real.sinh r ^ 2) * s^2 * Real.cos_sq_add_sin_sq φ

/-- The covariance term has the sum of the phases, including its sign. -/
theorem spectrum (r θ φ t s : ℝ) :
    transform (law r θ φ) t s =
      (Real.exp (-(A r * (t^2 + s^2) + 2 * B r * Real.cos (θ+φ) * t * s)/4) : ℂ) := by
  rw [transform, law,
    integral_map ((left_measurable r θ).prodMk (right_measurable r φ)).aemeasurable
      (by fun_prop), ← frequency_sq, ← four]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [left, right]
  congr 3
  ring

private theorem transform_dual (ν : Measure (ℝ × ℝ)) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ν L = transform ν (L (1,0)) (L (0,1)) := by
  have hf (z : ℝ × ℝ) : L z = L (1,0) * z.1 + L (0,1) * z.2 := by
    calc
      L z = L (z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul]; simp [mul_comm]
  rw [charFunDual_apply, transform]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hf z])

/-- A measured joint law with the predicted spectrum equals the law of
the two local functions of a setting-independent sample. -/
theorem law_unique {r θ φ : ℝ} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (h : ∀ t s : ℝ, transform ν t s =
      (Real.exp (-(A r * (t^2 + s^2) + 2 * B r * Real.cos (θ+φ) * t * s)/4) : ℂ)) :
    ν = law r θ φ := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [transform_dual, transform_dual, h, spectrum]

end
end PhyslibQuantumOptics.Homodyne
