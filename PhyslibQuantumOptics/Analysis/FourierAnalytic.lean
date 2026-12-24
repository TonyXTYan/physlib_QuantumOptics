/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import PhyslibQuantumOptics.Analysis.PuncturedIdentity

/-!
# Paley–Wiener analyticity in several variables

Let `(X, μ)` be a measure space, `f : X → ℂ` integrable and `φ : X → (ι → ℝ)` a bounded
measurable map (`ι` finite), bounded `μ`-a.e. Then

`G(z) = ∫ f(x) exp(i ∑ᵢ zᵢ φ(x)ᵢ) dμ(x)`,  `z ∈ ℂⁿ`,

is complex differentiable on all of `ℂⁿ` (differentiation under the integral sign, dominated
by `‖f‖ · C`), hence entire (holomorphic ⇒ analytic in several variables, Osgood's lemma, from TauCeti), and its
restriction to real `k ∈ ℝⁿ`, the Fourier transform of the pushed-forward measure
`φ_*(f μ)`, is real-analytic on all of `ℝⁿ`.

The usual case: `X = ℝⁿ`, `μ` Lebesgue measure restricted to a ball, `φ = id`: the Fourier
transform of a compactly supported integrable function is real-analytic.

For far-field patterns: `farFieldExt μ f φ κ k = f̂(κ k/|k|)` is the degree-0 homogeneous
extension of a far field sampled on the sphere of radius `κ`; it is real-analytic on
`ℝⁿ \ {0}` (`analyticOnNhd_farFieldExt`), so the identity theorem on the punctured space
applies (`farFieldExt_eqOn_of_eqOn_open`). That a given scattering problem's far field *is*
`f̂` on the sphere (the radiating-source representation) is a modelling input, not proved here.
-/

open MeasureTheory Complex Set Filter Metric
open scoped Topology

namespace PhyslibQuantumOptics

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- The linear form `z ↦ ∑ᵢ zᵢ yᵢ` on `ℂⁿ` for a real vector `y`. -/
noncomputable def pairingCLM (y : ι → ℝ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (y i : ℂ) • ContinuousLinearMap.proj i

@[simp] lemma pairingCLM_apply (y : ι → ℝ) (z : ι → ℂ) :
    pairingCLM y z = ∑ i, (y i : ℂ) * z i := by
  simp [pairingCLM]

lemma norm_pairingCLM_le (y : ι → ℝ) {R : ℝ} (hy : ‖y‖ ≤ R) :
    ‖pairingCLM y‖ ≤ Fintype.card ι * R := by
  unfold pairingCLM
  calc ‖∑ i, (y i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)‖
      ≤ ∑ i, ‖(y i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, R := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (norm_smul_le (y i : ℂ) (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)).trans ?_
        have h1 : ‖(ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
            simpa using norm_le_pi_norm z i
        have h2 : ‖(y i : ℂ)‖ ≤ R := by
          rw [Complex.norm_real]; exact (norm_le_pi_norm y i).trans hy
        nlinarith [norm_nonneg (y i : ℂ),
          norm_nonneg (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)]
    _ = Fintype.card ι * R := by simp

lemma norm_cexp_I_mul_le' (a : ℂ) : ‖cexp (I * a)‖ ≤ Real.exp ‖a‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  calc (I * a).re ≤ ‖I * a‖ := Complex.re_le_norm _
    _ = ‖a‖ := by simp

/-- Fourier–Laplace transform of `f μ` pushed forward by a bounded `φ`. -/
noncomputable def fourierLaplace (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (z : ι → ℂ) : ℂ :=
  ∫ x, f x * cexp (I * pairingCLM (φ x) z) ∂μ

lemma continuous_pairingCLM : Continuous (pairingCLM : (ι → ℝ) → (ι → ℂ) →L[ℂ] ℂ) := by
  unfold pairingCLM
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_ofReal.comp (continuous_apply i)).smul continuous_const)

lemma norm_pairingCLM_apply_le (y : ι → ℝ) {R : ℝ} (hy : ‖y‖ ≤ R) (z : ι → ℂ) :
    ‖pairingCLM y z‖ ≤ Fintype.card ι * R * ‖z‖ :=
  ((pairingCLM y).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (norm_pairingCLM_le y hy) (norm_nonneg z))

theorem hasFDerivAt_fourierLaplace {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R)
    (z₀ : ι → ℂ) :
    HasFDerivAt (fourierLaplace μ f φ)
      (∫ x, (f x * cexp (I * pairingCLM (φ x) z₀) * I) • pairingCLM (φ x) ∂μ) z₀ := by
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hR'' : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R' := hR.mono fun x hx => hx.trans (le_max_left _ _)
  set C : ℝ := Fintype.card ι * R'
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hR'0
  have hℓ : AEStronglyMeasurable (fun x => pairingCLM (φ x)) μ :=
    continuous_pairingCLM.comp_aestronglyMeasurable hφ
  have hFm : ∀ z : ι → ℂ, AEStronglyMeasurable (fun x => f x * cexp (I * pairingCLM (φ x) z)) μ :=
    fun z => hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul
          ((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_aestronglyMeasurable hℓ)))
  have hexp : ∀ᵐ x ∂μ, ∀ z : ι → ℂ, ‖cexp (I * pairingCLM (φ x) z)‖ ≤ Real.exp (C * ‖z‖) := by
    filter_upwards [hR''] with x hx z
    refine (norm_cexp_I_mul_le' _).trans (Real.exp_le_exp.2 ?_)
    exact norm_pairingCLM_apply_le _ hx z
  unfold fourierLaplace
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (s := ball z₀ 1)
    (F' := fun z x => (f x * cexp (I * pairingCLM (φ x) z) * I) • pairingCLM (φ x))
    (bound := fun x => ‖f x‖ * Real.exp (C * (‖z₀‖ + 1)) * C)
    (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hFm) ?_ ?_ ?_ ?_ ?_
  · -- integrable at z₀
    refine Integrable.mono' (hf.norm.mul_const (Real.exp (C * ‖z₀‖))) (hFm z₀) ?_
    filter_upwards [hexp] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hx z₀) (norm_nonneg _)
  · -- measurability of the derivative
    have h1 : AEStronglyMeasurable (fun x => f x * cexp (I * pairingCLM (φ x) z₀) * I) μ :=
      (hFm z₀).mul aestronglyMeasurable_const
    exact h1.smul hℓ
  · -- bound
    filter_upwards [hexp, hR''] with x hx hxR z hz
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_le_of_mem_closedBall (ball_subset_closedBall hz)
      have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        simpa using norm_le_insert' z z₀
      have h3 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    refine mul_le_mul ?_ (norm_pairingCLM_le _ hxR) (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_left ((hx z).trans ?_) (norm_nonneg _)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz' hC)
  · exact (hf.norm.mul_const _).mul_const _
  · refine Eventually.of_forall fun x z _ => ?_
    have h := (((pairingCLM (φ x)).hasFDerivAt (x := z)).const_mul I).cexp.const_mul (f x)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring

theorem differentiable_fourierLaplace {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R) :
    Differentiable ℂ (fourierLaplace μ f φ) :=
  fun z => (hasFDerivAt_fourierLaplace hf hφ hR z).differentiableAt

/-- **Paley–Wiener, several variables.** The Fourier–Laplace transform is entire on `ℂⁿ`. -/
theorem analyticOnNhd_fourierLaplace {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R) :
    AnalyticOnNhd ℂ (fourierLaplace μ f φ) univ :=
  (differentiable_fourierLaplace hf hφ hR).differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ

/-- The real embedding `ℝⁿ → ℂⁿ`. -/
noncomputable def ofRealPiCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i)

omit [Fintype ι] in
@[simp] lemma ofRealPiCLM_apply (k : ι → ℝ) (i : ι) : ofRealPiCLM k i = (k i : ℂ) := rfl

/-- The Fourier transform `k ↦ ∫ f(x) e^{i k·φ(x)} dμ` (real `k`). -/
noncomputable def fourierBounded (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (k : ι → ℝ) : ℂ :=
  ∫ x, f x * cexp (I * ∑ i, (φ x i : ℂ) * (k i : ℂ)) ∂μ

lemma fourierBounded_eq (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) :
    fourierBounded μ f φ = fourierLaplace μ f φ ∘ ofRealPiCLM := by
  ext k; simp [fourierBounded, fourierLaplace]

/-- **Real-analyticity of the Fourier transform of a bounded source** on all of `ℝⁿ`. -/
theorem analyticOnNhd_fourierBounded {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R) :
    AnalyticOnNhd ℝ (fourierBounded μ f φ) univ := by
  intro k _
  rw [fourierBounded_eq]
  exact ((analyticOnNhd_fourierLaplace hf hφ hR _ (mem_univ _)).restrictScalars).comp
    (ofRealPiCLM.analyticAt k)

/-- **The usual case**: a source integrable on a bounded measurable set `s ⊆ ℝⁿ`, with
`μ = volume.restrict s` and `φ = id`. The bound holds `μ`-a.e. (on `s`), not on all of `ℝⁿ`. -/
theorem analyticOnNhd_fourierBounded_restrict {f : (ι → ℝ) → ℂ} {s : Set (ι → ℝ)} {R : ℝ}
    (hs : MeasurableSet s) (hsR : s ⊆ closedBall 0 R) (hf : IntegrableOn f s) :
    AnalyticOnNhd ℝ (fourierBounded (volume.restrict s) f id) univ :=
  analyticOnNhd_fourierBounded hf aestronglyMeasurable_id
    ((ae_restrict_mem hs).mono fun x hx => by simpa using hsR hx)

/-! ### Far-field extension: degree-0 homogeneous, analytic off the origin -/

/-- `∑ᵢ kᵢ²`. -/
noncomputable def sqNorm (k : ι → ℝ) : ℝ := ∑ i, k i ^ 2

lemma sqNorm_pos {k : ι → ℝ} (hk : k ≠ 0) : 0 < sqNorm k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine lt_of_lt_of_le (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)) ?_
  exact Finset.single_le_sum (f := fun i => k i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- Unit direction `k / |k|`, written as `exp(-½ log |k|²) • k` so analyticity is immediate. -/
noncomputable def direction (k : ι → ℝ) : ι → ℝ := Real.exp (-(1 / 2) * Real.log (sqNorm k)) • k

lemma analyticAt_sqNorm (k : ι → ℝ) : AnalyticAt ℝ sqNorm k := by
  have : sqNorm = fun k : ι → ℝ => ∑ i, k i ^ 2 := rfl
  rw [this]
  refine Finset.analyticAt_fun_sum (𝕜 := ℝ) (E := ι → ℝ) (F := ℝ) (Finset.univ : Finset ι) fun i _ => ?_
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt k).pow 2

lemma analyticAt_direction {k : ι → ℝ} (hk : k ≠ 0) : AnalyticAt ℝ direction k := by
  have h1 : AnalyticAt ℝ (fun k => Real.log (sqNorm k)) k :=
    (analyticAt_log (sqNorm_pos hk)).comp (analyticAt_sqNorm k)
  have h2 : AnalyticAt ℝ (fun k => Real.exp (-(1 / 2) * Real.log (sqNorm k))) k :=
    (analyticAt_const.mul h1).rexp
  exact h2.smul analyticAt_id

/-- `direction k = |k|⁻¹ • k` with `|k| = √(∑ kᵢ²)`. -/
lemma direction_eq (k : ι → ℝ) (hk : k ≠ 0) :
    direction k = (Real.sqrt (sqNorm k))⁻¹ • k := by
  have hs := sqNorm_pos hk
  unfold direction
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, Real.rpow_def_of_pos hs]
  ring_nf

lemma sqNorm_smul (t : ℝ) (k : ι → ℝ) : sqNorm (t • k) = t ^ 2 * sqNorm k := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- `direction k` lies on the Euclidean unit sphere whenever `k ≠ 0`. -/
lemma sqNorm_direction {k : ι → ℝ} (hk : k ≠ 0) : sqNorm (direction k) = 1 := by
  have hs := sqNorm_pos hk
  rw [direction_eq k hk, sqNorm_smul, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- `direction` fixes unit vectors. -/
lemma direction_of_sqNorm_eq_one {u : ι → ℝ} (hu : sqNorm u = 1) : direction u = u := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h, sqNorm] at hu
  rw [direction_eq u hu0, hu, Real.sqrt_one, inv_one, one_smul]

/-- `direction` is idempotent off the origin. -/
lemma direction_direction {k : ι → ℝ} (hk : k ≠ 0) : direction (direction k) = direction k :=
  direction_of_sqNorm_eq_one (sqNorm_direction hk)

/-- `direction` is invariant under positive radial scaling. -/
lemma direction_smul_pos {t : ℝ} (ht : 0 < t) {k : ι → ℝ} (hk : k ≠ 0) :
    direction (t • k) = direction k := by
  have htk : t • k ≠ 0 := smul_ne_zero ht.ne' hk
  rw [direction_eq _ htk, direction_eq _ hk, sqNorm_smul, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ ht.ne']

/-- **Degree-0 homogeneous extension of a far-field pattern.** For a far field given by the
Fourier transform of a bounded source sampled on the sphere of radius `κ`,
`F(k) := f̂(κ k/|k|)`. -/
noncomputable def farFieldExt (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (κ : ℝ)
    (k : ι → ℝ) : ℂ :=
  fourierBounded μ f φ (κ • direction k)

/-- `farFieldExt` is degree-0 homogeneous on positive rays. -/
theorem farFieldExt_smul_pos {μ : Measure X} {f : X → ℂ} {φ : X → ι → ℝ} {κ t : ℝ}
    (ht : 0 < t) {k : ι → ℝ} (hk : k ≠ 0) :
    farFieldExt μ f φ κ (t • k) = farFieldExt μ f φ κ k := by
  simp only [farFieldExt, direction_smul_pos ht hk]

/-- `farFieldExt` depends only on the unit direction `direction k`. -/
theorem farFieldExt_direction {μ : Measure X} {f : X → ℂ} {φ : X → ι → ℝ} {κ : ℝ}
    {k : ι → ℝ} (hk : k ≠ 0) :
    farFieldExt μ f φ κ (direction k) = farFieldExt μ f φ κ k := by
  simp only [farFieldExt, direction_direction hk]

/-- **Far fields are real-analytic off the origin.** The homogeneous extension of the far field of a bounded, integrable
source is real-analytic on `ℝⁿ \ {0}`. -/
theorem analyticOnNhd_farFieldExt {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R) (κ : ℝ) :
    AnalyticOnNhd ℝ (farFieldExt μ f φ κ) {0}ᶜ := by
  intro k hk
  have hk' : k ≠ 0 := hk
  exact (analyticOnNhd_fourierBounded hf hφ hR _ (mem_univ _)).comp
    (((ContinuousLinearMap.lsmul ℝ ℝ κ : (ι → ℝ) →L[ℝ] (ι → ℝ)).analyticAt _).comp
      (analyticAt_direction hk'))

/-- The same on Euclidean space, where `direction` is literally `k / ‖k‖`. -/
theorem analyticOnNhd_farFieldExt_euclidean {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → ι → ℝ} (hφ : AEStronglyMeasurable φ μ) {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖φ x‖ ≤ R) (κ : ℝ) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ ι =>
      farFieldExt μ f φ κ (EuclideanSpace.equiv ι ℝ k)) {0}ᶜ := by
  intro k hk
  have hk' : EuclideanSpace.equiv ι ℝ k ≠ 0 := by
    intro h; exact hk ((EuclideanSpace.equiv ι ℝ).injective (h.trans (map_zero _).symm))
  exact (analyticOnNhd_farFieldExt hf hφ hR κ _ hk').comp
    ((EuclideanSpace.equiv ι ℝ : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).analyticAt k)

lemma sqrt_sqNorm_eq_norm (k : EuclideanSpace ℝ ι) :
    Real.sqrt (sqNorm (EuclideanSpace.equiv ι ℝ k)) = ‖k‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [sqNorm, Real.norm_eq_abs, sq_abs]

/-- **Aperture identity theorem for far fields of bounded sources** (`n ≥ 2`). If two such
far fields are proportional on a nonempty open cone of directions, they are proportional in
every direction. The two sources are independent: different measure spaces, supports, bounding
radii and sampling radii `κ₁`, `κ₂` are allowed. -/
theorem farFieldExt_eqOn_of_eqOn_open (hn : 1 < Module.rank ℝ (ι → ℝ))
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (hf₁ : Integrable f₁ μ₁) (hf₂ : Integrable f₂ μ₂)
    {φ₁ : X₁ → ι → ℝ} {φ₂ : X₂ → ι → ℝ} (hφ₁ : AEStronglyMeasurable φ₁ μ₁)
    (hφ₂ : AEStronglyMeasurable φ₂ μ₂) {R₁ R₂ : ℝ} (hR₁ : ∀ᵐ x ∂μ₁, ‖φ₁ x‖ ≤ R₁)
    (hR₂ : ∀ᵐ x ∂μ₂, ‖φ₂ x‖ ≤ R₂) (κ₁ κ₂ : ℝ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ}
    (h : EqOn (farFieldExt μ₁ f₁ φ₁ κ₁) (c • farFieldExt μ₂ f₂ φ₂ κ₂) U) :
    EqOn (farFieldExt μ₁ f₁ φ₁ κ₁) (c • farFieldExt μ₂ f₂ φ₂ κ₂) {0}ᶜ :=
  eqOn_punctured_of_eqOn_open hn (analyticOnNhd_farFieldExt hf₁ hφ₁ hR₁ κ₁)
    (analyticOnNhd_farFieldExt hf₂ hφ₂ hR₂ κ₂) hU hUne hU0 h

/-- The open cone in `ℝⁿ \ {0}` generated by a subset `W` of the Euclidean unit sphere
`{u : ι → ℝ // sqNorm u = 1}`. -/
noncomputable def directionCone (W : Set {u : ι → ℝ // sqNorm u = 1}) : Set (ι → ℝ) :=
  {k | ∃ hk : k ≠ 0, (⟨direction k, sqNorm_direction hk⟩ : {u : ι → ℝ // sqNorm u = 1}) ∈ W}

lemma directionCone_subset_compl_zero (W : Set {u : ι → ℝ // sqNorm u = 1}) :
    directionCone W ⊆ {0}ᶜ :=
  fun _ ⟨hk, _⟩ => hk

lemma directionCone_nonempty {W : Set {u : ι → ℝ // sqNorm u = 1}} (hW : W.Nonempty) :
    (directionCone W).Nonempty := by
  obtain ⟨⟨u, hu⟩, huW⟩ := hW
  have hu0 : u ≠ 0 := by
    intro h
    simp [h, sqNorm] at hu
  refine ⟨u, hu0, ?_⟩
  have heq : (⟨direction u, sqNorm_direction hu0⟩ : {u : ι → ℝ // sqNorm u = 1}) = ⟨u, hu⟩ :=
    Subtype.ext (direction_of_sqNorm_eq_one hu)
  rwa [heq]

/-- Lifting an open patch on the Euclidean unit sphere gives an open cone in `ℝⁿ \ {0}`. -/
theorem isOpen_directionCone {W : Set {u : ι → ℝ // sqNorm u = 1}} (hW : IsOpen W) :
    IsOpen (directionCone W) := by
  obtain ⟨S, hS, rfl⟩ := isOpen_induced_iff.1 hW
  have hEq : directionCone (Subtype.val ⁻¹' S) = {0}ᶜ ∩ direction ⁻¹' S := by
    ext k
    constructor
    · rintro ⟨hk, h⟩
      exact ⟨hk, h⟩
    · rintro ⟨hk, h⟩
      exact ⟨hk, h⟩
  rw [hEq, isOpen_iff_mem_nhds]
  intro k ⟨hk, hkS⟩
  have hk' : k ≠ 0 := hk
  exact inter_mem ((isOpen_compl_singleton (x := (0 : ι → ℝ))).mem_nhds hk)
    ((analyticAt_direction hk').continuousAt.preimage_mem_nhds (hS.mem_nhds hkS))

/-- **Sphere-patch aperture identity theorem for far fields of bounded sources** (`n ≥ 2`).
If two far fields are proportional on a nonempty open patch `W` of the unit sphere, they are
proportional on all of `ℝⁿ \ {0}` (and hence in every unit direction). -/
theorem farFieldExt_eqOn_of_eqOn_sphere_open (hn : 1 < Module.rank ℝ (ι → ℝ))
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (hf₁ : Integrable f₁ μ₁) (hf₂ : Integrable f₂ μ₂)
    {φ₁ : X₁ → ι → ℝ} {φ₂ : X₂ → ι → ℝ} (hφ₁ : AEStronglyMeasurable φ₁ μ₁)
    (hφ₂ : AEStronglyMeasurable φ₂ μ₂) {R₁ R₂ : ℝ} (hR₁ : ∀ᵐ x ∂μ₁, ‖φ₁ x‖ ≤ R₁)
    (hR₂ : ∀ᵐ x ∂μ₂, ‖φ₂ x‖ ≤ R₂) (κ₁ κ₂ : ℝ)
    {W : Set {u : ι → ℝ // sqNorm u = 1}} (hW : IsOpen W) (hWne : W.Nonempty) {c : ℂ}
    (h : ∀ u ∈ W, farFieldExt μ₁ f₁ φ₁ κ₁ u.1 = c * farFieldExt μ₂ f₂ φ₂ κ₂ u.1) :
    EqOn (farFieldExt μ₁ f₁ φ₁ κ₁) (c • farFieldExt μ₂ f₂ φ₂ κ₂) {0}ᶜ := by
  refine farFieldExt_eqOn_of_eqOn_open hn hf₁ hf₂ hφ₁ hφ₂ hR₁ hR₂ κ₁ κ₂
    (isOpen_directionCone hW) (directionCone_nonempty hWne) (directionCone_subset_compl_zero W) ?_
  intro k ⟨hk, hkW⟩
  change farFieldExt μ₁ f₁ φ₁ κ₁ k = c * farFieldExt μ₂ f₂ φ₂ κ₂ k
  rw [← farFieldExt_direction (μ := μ₁) (f := f₁) (φ := φ₁) (κ := κ₁) hk,
    ← farFieldExt_direction (μ := μ₂) (f := f₂) (φ := φ₂) (κ := κ₂) hk]
  exact h ⟨direction k, sqNorm_direction hk⟩ hkW

end PhyslibQuantumOptics
