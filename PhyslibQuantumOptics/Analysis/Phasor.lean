/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Analysis.Helmholtz
import MaxwellHelmholtz.MagneticHelmholtz

/-!
# Analyticity of source-free Maxwell phasors

Lean4EM uses the time dependence `exp (−iωt)` and complex fields on `Fin 3 → ℝ`.
We pull back each component along the coordinate map from Euclidean three-space.
Its Euclidean Laplacian is the sum of the three Cartesian second partials, so the
source-free Maxwell equations give the scalar Helmholtz equation with real
`κ = √(ω²με)`. Analyticity is over the real spatial variables.

The Maxwell equations and constant, positive material parameters hold globally.
Lean4EM requires global componentwise `C²` regularity of the field under study and
differentiability of the other field at the point of evaluation. Continuation
here concerns a component vanishing on a neighbourhood inside one homogeneous
region. Radiation conditions and uniqueness for scattering remain separate.
-/

open InnerProductSpace Laplacian MaxwellHelmholtz Set Filter
open scoped Topology

namespace PhyslibQuantumOptics

/-- A Cartesian component of a complex phasor, in Euclidean spatial coordinates. -/
def phasorComponent (F : VectorField) (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  F x.ofLp a

variable {F : VectorField} {a : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}

/-- At a `C²` point the Cartesian component of Lean4EM's vector Laplacian is
the Euclidean Laplacian of the corresponding component. -/
theorem laplacian_phasorComponent (hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp) :
    Δ (phasorComponent F a) x = vectorLaplacian F x.ofLp a := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  let f : ScalarField := fun y => F y a
  obtain ⟨U, hU, h⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  have hx : L x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  change Δ (f ∘ L) x = ∑ i, secondPartial i i f x.ofLp
  rw [laplacian_comp_clm_apply L isOpen_interior (h.mono interior_subset) hx
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : L (EuclideanSpace.basisFun (Fin 3) ℝ i) = cartesianBasis i := by
    funext j
    change EuclideanSpace.basisFun (Fin 3) ℝ i j = _
    simp [cartesianBasis]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x.ofLp :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hi, iteratedFDeriv_two_apply]
  unfold secondPartial partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (cartesianBasis i))]
  simp
  rfl

/-- The scalar Helmholtz equation for one component. The squared wave number
`q` is a nonnegative real embedded in the complex coefficients of Lean4EM. -/
theorem helmholtz_phasorComponent {q : ℝ} (hq : 0 ≤ q)
    (hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp)
    (heq : vectorLaplacian F x.ofLp + (q : ℂ) • F x.ofLp = 0) :
    Δ (phasorComponent F a) x + (Real.sqrt q) ^ 2 • phasorComponent F a x = 0 := by
  rw [laplacian_phasorComponent hf, Real.sq_sqrt hq]
  exact congrFun heq a

variable {Ω : Set (EuclideanSpace ℝ (Fin 3))}

/-- A component of a vector Helmholtz solution is real-analytic on any open set
where it is `C²` and the equation holds with a constant nonnegative real coefficient. -/
theorem analyticOnNhd_phasorComponent (hΩ : IsOpen Ω) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => F y a) x.ofLp)
    (heq : ∀ x ∈ Ω, vectorLaplacian F x.ofLp + (q : ℂ) • F x.ofLp = 0) :
    AnalyticOnNhd ℝ (phasorComponent F a) Ω := by
  apply analyticOnNhd_of_helmholtz (κ := Real.sqrt q) hΩ
  · intro x hx
    exact ((hf x hx).comp x (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contDiffAt).contDiffWithinAt
  · exact fun x hx => helmholtz_phasorComponent hq (hf x hx) (heq x hx)

variable (M : FreeSpaceMaxwellSystem)

private theorem waveNumberSq_nonneg : 0 ≤ M.ω ^ 2 * M.μ * M.ε :=
  mul_nonneg (mul_nonneg (sq_nonneg _) M.mu_pos.le) M.epsilon_pos.le

/-- Electric components are real-analytic on `Ω` when `E` is componentwise `C²`
everywhere and each component of `H` is differentiable on the open set `Ω`. -/
theorem analyticOnNhd_electricComponent (hΩ : IsOpen Ω)
    (hE : ∀ y, ComponentwiseContDiffAt 2 M.E y)
    (hH : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (fun y => M.H y i) x.ofLp)
    (a : Fin 3) : AnalyticOnNhd ℝ (phasorComponent M.E a) Ω :=
  analyticOnNhd_phasorComponent hΩ (waveNumberSq_nonneg M) (fun x _ => hE x.ofLp a)
    (fun x hx => M.electricField_helmholtz x.ofLp hE (hH x hx))

/-- Magnetic components obey the same conclusion with the regularity assumptions
on `E` and `H` interchanged. -/
theorem analyticOnNhd_magneticComponent (hΩ : IsOpen Ω)
    (hH : ∀ y, ComponentwiseContDiffAt 2 M.H y)
    (hE : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (fun y => M.E y i) x.ofLp)
    (a : Fin 3) : AnalyticOnNhd ℝ (phasorComponent M.H a) Ω :=
  analyticOnNhd_phasorComponent hΩ (waveNumberSq_nonneg M) (fun x _ => hH x.ofLp a)
    (fun x hx => M.magneticField_helmholtz x.ofLp hH (hE x hx))

/-- On a connected open set an electric phasor component vanishing near one
point vanishes everywhere, under the same regularity as for analyticity. -/
theorem eqOn_zero_electricComponent (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hE : ∀ y, ComponentwiseContDiffAt 2 M.E y)
    (hH : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (fun y => M.H y i) x.ofLp)
    (hx : x ∈ Ω) (h0 : phasorComponent M.E a =ᶠ[𝓝 x] 0) :
    EqOn (phasorComponent M.E a) 0 Ω :=
  (analyticOnNhd_electricComponent M hΩ hE hH a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc hx h0

/-- The corresponding continuation result for a magnetic component. -/
theorem eqOn_zero_magneticComponent (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hH : ∀ y, ComponentwiseContDiffAt 2 M.H y)
    (hE : ∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (fun y => M.E y i) x.ofLp)
    (hx : x ∈ Ω) (h0 : phasorComponent M.H a =ᶠ[𝓝 x] 0) :
    EqOn (phasorComponent M.H a) 0 Ω :=
  (analyticOnNhd_magneticComponent M hΩ hH hE a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc hx h0

end PhyslibQuantumOptics
