/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Free-space Helmholtz equation: analyticity and unique continuation

Let `E` be a finite-dimensional real inner product space (physical space `ℝ³`) and `u : E → F`
(`F` finite-dimensional, e.g. `ℂ`) a `C²` solution of the Helmholtz equation `Δu + κ²u = 0` on
an open set `Ω`. Then:

* `analyticOnNhd_of_helmholtz` : `u` is real-analytic on `Ω`;
* `eqOn_zero_of_helmholtz` (**unique continuation**) : if moreover `Ω` is connected and `u`
  vanishes near one point of `Ω`, then `u = 0` on all of `Ω`.

## Proof

The lift `v(x, t) = e^{κt} u(x)` on `E × ℝ` (with the `L²` product inner product) satisfies
`Δv = e^{κt}(Δu + κ²u) = 0`, so `v` is harmonic on `Ω × ℝ`, hence real-analytic
(`InnerProductSpace.HarmonicAt.analyticAt`, TauCeti: harmonic ⇒ analytic via the Poisson
integral). Then `u = v(·, 0)` is analytic, and unique continuation is Mathlib's identity theorem
for analytic functions on a connected open set.

This is the free-space (constant-coefficient) case only: it does not continue solutions through
interfaces or anisotropic media.
-/

open InnerProductSpace Laplacian Set Filter
open scoped Topology Gradient

namespace PhyslibQuantumOptics

section CompRight

variable {E' G F : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Laplacian of `w ∘ L` for a continuous linear map `L` (not necessarily invertible), at a
point where `w` is `C²` on an open neighbourhood of `L p`. -/
theorem laplacian_comp_clm_apply (L : E' →L[ℝ] G) {w : G → F} {U : Set G} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 2 w U) {p : E'} (hp : L p ∈ U) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E') :
    Δ (w ∘ L) p = ∑ i, iteratedFDeriv ℝ 2 w (L p) ![L (b i), L (b i)] := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w ∘ L) b) p]
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hw hU.uniqueDiffOn hU'.uniqueDiffOn hp
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hU' hp, iteratedFDerivWithin_of_isOpen 2 hU hp] at h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

end CompRight

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First coordinate `E × ℝ → E` of the `L²` product. -/
noncomputable abbrev pfst : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
/-- Second coordinate `E × ℝ → ℝ` of the `L²` product. -/
noncomputable abbrev psnd : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ

/-- The orthonormal basis of `E × ℝ` used below. -/
noncomputable abbrev prodBasis :
    OrthonormalBasis (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ ℝ)) ℝ (WithLp 2 (E × ℝ)) :=
  (stdOrthonormalBasis ℝ E).prod (stdOrthonormalBasis ℝ ℝ)

lemma iteratedFDeriv_two_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : G → F) (x : G) : iteratedFDeriv ℝ 2 w x ![0, 0] = 0 :=
  (iteratedFDeriv ℝ 2 w x).map_coord_zero (0 : Fin 2) (by simp)

/-- `Δ (w ∘ fst) = (Δ w) ∘ fst`. -/
theorem laplacian_comp_pfst {w : E → F} {U : Set E} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    {p : WithLp 2 (E × ℝ)} (hp : pfst p ∈ U) :
    Δ (w ∘ pfst) p = Δ w (pfst p) := by
  rw [laplacian_comp_clm_apply pfst hU hw hp prodBasis, Fintype.sum_sum_type,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w (stdOrthonormalBasis ℝ E)) _]
  simp [iteratedFDeriv_two_zero]

/-- `Δ (φ ∘ snd) = φ'' ∘ snd`. -/
theorem laplacian_comp_psnd {φ : ℝ → F} (hφ : ContDiff ℝ 2 φ) (p : WithLp 2 (E × ℝ)) :
    Δ (φ ∘ (psnd : WithLp 2 (E × ℝ) →L[ℝ] ℝ)) p = iteratedDeriv 2 φ (psnd p) := by
  rw [laplacian_comp_clm_apply psnd isOpen_univ hφ.contDiffOn (mem_univ _) prodBasis,
    Fintype.sum_sum_type, ← laplacian_eq_iteratedDeriv_real,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ (stdOrthonormalBasis ℝ ℝ)) _]
  simp [iteratedFDeriv_two_zero]

/-- The gradient of a function of `t` alone has no `E`-component. -/
lemma pfst_gradient_comp_psnd {φ : ℝ → ℝ} (p : WithLp 2 (E × ℝ))
    (hφ : DifferentiableAt ℝ φ (psnd p)) :
    pfst (∇ (φ ∘ psnd) p) = 0 := by
  set a := pfst (∇ (φ ∘ psnd) p)
  have hd : fderiv ℝ (φ ∘ psnd) p = (fderiv ℝ φ (psnd p)).comp psnd :=
    (hφ.hasFDerivAt.comp p psnd.hasFDerivAt).fderiv
  have h := inner_gradient_left (𝕜 := ℝ) (f := φ ∘ psnd) (x := p) (y := WithLp.toLp 2 (a, 0))
  rw [hd, WithLp.prod_inner_apply] at h
  simp only [ContinuousLinearMap.comp_apply, WithLp.sndL_apply, inner_zero_right, add_zero] at h
  have e : (WithLp.toLp 2 (a, (0 : ℝ))).snd = 0 := rfl
  rw [e, map_zero] at h
  exact inner_self_eq_zero.1 h

/-- The harmonic lift `v(x, t) = e^{κt} u(x)` of a solution of `Δu + κ²u = 0`. -/
noncomputable def helmholtzLift (κ : ℝ) (u : E → F) : WithLp 2 (E × ℝ) → F :=
  fun p => Real.exp (κ * psnd p) • u (pfst p)

/-- `Δ (e^{κt} u(x)) = e^{κt} (Δu + κ²u)(x)`. -/
theorem laplacian_helmholtzLift {κ : ℝ} {u : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {p : WithLp 2 (E × ℝ)} (hp : pfst p ∈ Ω) :
    Δ (helmholtzLift κ u) p =
      Real.exp (κ * psnd p) • (Δ u (pfst p) + κ ^ 2 • u (pfst p)) := by
  set φ : ℝ → ℝ := fun t => Real.exp (κ * t)
  have hφ : ContDiff ℝ 2 φ := (contDiff_const.mul contDiff_id).exp
  have hf : ContDiffAt ℝ 2 (φ ∘ psnd) p := hφ.contDiffAt.comp p (psnd (E := E)).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 2 (u ∘ pfst) p :=
    (hu.contDiffAt (hΩ.mem_nhds hp)).comp p (pfst (E := E)).contDiff.contDiffAt
  have hgd : fderiv ℝ (u ∘ pfst) p = (fderiv ℝ u (pfst p)).comp pfst :=
    (((hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp p
      pfst.hasFDerivAt).fderiv
  have h := hf.laplacian_fun_smul hg
  have hL : helmholtzLift κ u = fun y => (φ ∘ psnd) y • (u ∘ pfst) y := rfl
  rw [hL, h, hgd, ContinuousLinearMap.comp_apply,
    pfst_gradient_comp_psnd p (hφ.differentiable (by norm_num) _), map_zero, smul_zero,
    add_zero, laplacian_comp_pfst hΩ hu hp, laplacian_comp_psnd hφ p]
  simp only [φ, iteratedDeriv_exp_const_mul, Function.comp_apply, smul_add, smul_smul]
  congr 1
  ring_nf

/-- **Free-space Helmholtz solutions are real-analytic.** -/
theorem analyticOnNhd_of_helmholtz [FiniteDimensional ℝ F] {κ : ℝ} {u : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hH : ∀ x ∈ Ω, Δ u x + κ ^ 2 • u x = 0) :
    AnalyticOnNhd ℝ u Ω := by
  intro x hx
  -- the embedding `x ↦ (x, 0)`
  set ι : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hι : ∀ y, ι y = WithLp.toLp 2 (y, 0) := fun y => rfl
  have hΩ' : IsOpen (pfst ⁻¹' Ω : Set (WithLp 2 (E × ℝ))) := hΩ.preimage pfst.continuous
  have hharm : HarmonicAt (helmholtzLift κ u) (ι x) := by
    refine ⟨?_, ?_⟩
    · exact (contDiff_const.mul (psnd (E := E)).contDiff).exp.contDiffAt.smul
        ((hu.contDiffAt (hΩ.mem_nhds (by simpa [hι] using hx))).comp _
          (pfst (E := E)).contDiff.contDiffAt)
    · have hmem : ι x ∈ pfst ⁻¹' Ω := by simpa [hι] using hx
      filter_upwards [hΩ'.mem_nhds hmem] with y hy
      rw [laplacian_helmholtzLift hΩ hu hy, hH _ hy, smul_zero]
      rfl
  have hv := hharm.analyticAt
  have hcomp : u = helmholtzLift κ u ∘ ι := by
    funext y; simp [helmholtzLift, hι]
  rw [hcomp]
  exact hv.comp (ι.analyticAt x)

/-- **Unique continuation for the free-space Helmholtz equation.** A `C²` solution of
`Δu + κ²u = 0` on a connected open set that vanishes near one point vanishes everywhere on it. -/
theorem eqOn_zero_of_helmholtz [FiniteDimensional ℝ F] {κ : ℝ} {u : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ x ∈ Ω, Δ u x + κ ^ 2 • u x = 0) {z : E} (hz : z ∈ Ω) (h0 : u =ᶠ[𝓝 z] 0) :
    EqOn u 0 Ω :=
  (analyticOnNhd_of_helmholtz hΩ hu hH).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hz h0

end PhyslibQuantumOptics
