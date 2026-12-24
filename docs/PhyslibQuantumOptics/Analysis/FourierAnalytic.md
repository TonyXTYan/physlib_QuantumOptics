# Paley–Wiener analyticity in several variables

Module `PhyslibQuantumOptics.Analysis.FourierAnalytic`, source [`PhyslibQuantumOptics/Analysis/FourierAnalytic.lean`](../../../PhyslibQuantumOptics/Analysis/FourierAnalytic.lean).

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

### `PhyslibQuantumOptics.pairingCLM`

The linear form `z ↦ ∑ᵢ zᵢ yᵢ` on `ℂⁿ` for a real vector `y`.

```lean
def PhyslibQuantumOptics.pairingCLM.{u_2} {ι : Type u_2} [Fintype ι] (y : ι → ℝ) : (ι → ℂ) →L[ℂ] ℂ
```

Definition:

```lean
noncomputable def pairingCLM (y : ι → ℝ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (y i : ℂ) • ContinuousLinearMap.proj i
```

### `PhyslibQuantumOptics.pairingCLM_apply`

```lean
theorem PhyslibQuantumOptics.pairingCLM_apply.{u_2} {ι : Type u_2} [Fintype ι] (y : ι → ℝ) (z : ι → ℂ) :
  (PhyslibQuantumOptics.pairingCLM y) z = ∑ i, ↑(y i) * z i
```

### `PhyslibQuantumOptics.norm_pairingCLM_le`

```lean
theorem PhyslibQuantumOptics.norm_pairingCLM_le.{u_2} {ι : Type u_2} [Fintype ι] (y : ι → ℝ) {R : ℝ}
  (hy : ‖y‖ ≤ R) : ‖PhyslibQuantumOptics.pairingCLM y‖ ≤ ↑(Fintype.card ι) * R
```

Hypotheses:

- `hy : ‖y‖ ≤ R`

### `PhyslibQuantumOptics.norm_cexp_I_mul_le'`

```lean
theorem PhyslibQuantumOptics.norm_cexp_I_mul_le' (a : ℂ) : ‖Complex.exp (Complex.I * a)‖ ≤ Real.exp ‖a‖
```

### `PhyslibQuantumOptics.fourierLaplace`

Fourier–Laplace transform of `f μ` pushed forward by a bounded `φ`.

```lean
def PhyslibQuantumOptics.fourierLaplace.{u_1, u_2} {X : Type u_1} {ι : Type u_2} [MeasurableSpace X]
  [Fintype ι] (μ : MeasureTheory.Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (z : ι → ℂ) : ℂ
```

Definition:

```lean
noncomputable def fourierLaplace (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (z : ι → ℂ) : ℂ :=
  ∫ x, f x * cexp (I * pairingCLM (φ x) z) ∂μ
```

### `PhyslibQuantumOptics.continuous_pairingCLM`

```lean
theorem PhyslibQuantumOptics.continuous_pairingCLM.{u_2} {ι : Type u_2} [Fintype ι] :
  Continuous PhyslibQuantumOptics.pairingCLM
```

### `PhyslibQuantumOptics.norm_pairingCLM_apply_le`

```lean
theorem PhyslibQuantumOptics.norm_pairingCLM_apply_le.{u_2} {ι : Type u_2} [Fintype ι] (y : ι → ℝ) {R : ℝ}
  (hy : ‖y‖ ≤ R) (z : ι → ℂ) : ‖(PhyslibQuantumOptics.pairingCLM y) z‖ ≤ ↑(Fintype.card ι) * R * ‖z‖
```

Hypotheses:

- `hy : ‖y‖ ≤ R`

### `PhyslibQuantumOptics.hasFDerivAt_fourierLaplace`

```lean
theorem PhyslibQuantumOptics.hasFDerivAt_fourierLaplace.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) (z₀ : ι → ℂ) :
  HasFDerivAt (PhyslibQuantumOptics.fourierLaplace μ f φ)
    (∫ (x : X),
      (f x * Complex.exp (Complex.I * (PhyslibQuantumOptics.pairingCLM (φ x)) z₀) * Complex.I) •
        PhyslibQuantumOptics.pairingCLM (φ x) ∂μ)
    z₀
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.differentiable_fourierLaplace`

```lean
theorem PhyslibQuantumOptics.differentiable_fourierLaplace.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) :
  Differentiable ℂ (PhyslibQuantumOptics.fourierLaplace μ f φ)
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.analyticOnNhd_fourierLaplace`

**Paley–Wiener, several variables.** The Fourier–Laplace transform is entire on `ℂⁿ`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_fourierLaplace.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) :
  AnalyticOnNhd ℂ (PhyslibQuantumOptics.fourierLaplace μ f φ) Set.univ
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.ofRealPiCLM`

The real embedding `ℝⁿ → ℂⁿ`.

```lean
def PhyslibQuantumOptics.ofRealPiCLM.{u_2} {ι : Type u_2} : (ι → ℝ) →L[ℝ] ι → ℂ
```

Definition:

```lean
noncomputable def ofRealPiCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i)
```

### `PhyslibQuantumOptics.ofRealPiCLM_apply`

```lean
theorem PhyslibQuantumOptics.ofRealPiCLM_apply.{u_2} {ι : Type u_2} (k : ι → ℝ) (i : ι) :
  PhyslibQuantumOptics.ofRealPiCLM k i = ↑(k i)
```

### `PhyslibQuantumOptics.fourierBounded`

The Fourier transform `k ↦ ∫ f(x) e^{i k·φ(x)} dμ` (real `k`).

```lean
def PhyslibQuantumOptics.fourierBounded.{u_1, u_2} {X : Type u_1} {ι : Type u_2} [MeasurableSpace X]
  [Fintype ι] (μ : MeasureTheory.Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (k : ι → ℝ) : ℂ
```

Definition:

```lean
noncomputable def fourierBounded (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (k : ι → ℝ) : ℂ :=
  ∫ x, f x * cexp (I * ∑ i, (φ x i : ℂ) * (k i : ℂ)) ∂μ
```

### `PhyslibQuantumOptics.fourierBounded_eq`

```lean
theorem PhyslibQuantumOptics.fourierBounded_eq.{u_1, u_2} {X : Type u_1} {ι : Type u_2} [MeasurableSpace X]
  [Fintype ι] (μ : MeasureTheory.Measure X) (f : X → ℂ) (φ : X → ι → ℝ) :
  PhyslibQuantumOptics.fourierBounded μ f φ =
    PhyslibQuantumOptics.fourierLaplace μ f φ ∘ ⇑PhyslibQuantumOptics.ofRealPiCLM
```

### `PhyslibQuantumOptics.analyticOnNhd_fourierBounded`

**Real-analyticity of the Fourier transform of a bounded source** on all of `ℝⁿ`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_fourierBounded.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.fourierBounded μ f φ) Set.univ
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.analyticOnNhd_fourierBounded_restrict`

**The usual case**: a source integrable on a bounded measurable set `s ⊆ ℝⁿ`, with
`μ = volume.restrict s` and `φ = id`. The bound holds `μ`-a.e. (on `s`), not on all of `ℝⁿ`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_fourierBounded_restrict.{u_2} {ι : Type u_2} [Fintype ι]
  {f : (ι → ℝ) → ℂ} {s : Set (ι → ℝ)} {R : ℝ} (hs : MeasurableSet s)
  (hsR : s ⊆ Metric.closedBall 0 R) (hf : MeasureTheory.IntegrableOn f s MeasureTheory.volume) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.fourierBounded (MeasureTheory.volume.restrict s) f id)
    Set.univ
```

Hypotheses:

- `hs : MeasurableSet s`
- `hsR : s ⊆ Metric.closedBall 0 R`
- `hf : MeasureTheory.IntegrableOn f s MeasureTheory.volume`

### Far-field extension: degree-0 homogeneous, analytic off the origin

### `PhyslibQuantumOptics.sqNorm`

`∑ᵢ kᵢ²`.

```lean
def PhyslibQuantumOptics.sqNorm.{u_2} {ι : Type u_2} [Fintype ι] (k : ι → ℝ) : ℝ
```

Definition:

```lean
noncomputable def sqNorm (k : ι → ℝ) : ℝ := ∑ i, k i ^ 2
```

### `PhyslibQuantumOptics.sqNorm_pos`

```lean
theorem PhyslibQuantumOptics.sqNorm_pos.{u_2} {ι : Type u_2} [Fintype ι] {k : ι → ℝ} (hk : k ≠ 0) :
  0 < PhyslibQuantumOptics.sqNorm k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.direction`

Unit direction `k / |k|`, written as `exp(-½ log |k|²) • k` so analyticity is immediate.

```lean
def PhyslibQuantumOptics.direction.{u_2} {ι : Type u_2} [Fintype ι] (k : ι → ℝ) : ι → ℝ
```

Definition:

```lean
noncomputable def direction (k : ι → ℝ) : ι → ℝ := Real.exp (-(1 / 2) * Real.log (sqNorm k)) • k
```

### `PhyslibQuantumOptics.analyticAt_sqNorm`

```lean
theorem PhyslibQuantumOptics.analyticAt_sqNorm.{u_2} {ι : Type u_2} [Fintype ι] (k : ι → ℝ) :
  AnalyticAt ℝ PhyslibQuantumOptics.sqNorm k
```

### `PhyslibQuantumOptics.analyticAt_direction`

```lean
theorem PhyslibQuantumOptics.analyticAt_direction.{u_2} {ι : Type u_2} [Fintype ι] {k : ι → ℝ}
  (hk : k ≠ 0) : AnalyticAt ℝ PhyslibQuantumOptics.direction k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.direction_eq`

`direction k = |k|⁻¹ • k` with `|k| = √(∑ kᵢ²)`.

```lean
theorem PhyslibQuantumOptics.direction_eq.{u_2} {ι : Type u_2} [Fintype ι] (k : ι → ℝ) (hk : k ≠ 0) :
  PhyslibQuantumOptics.direction k = (√(PhyslibQuantumOptics.sqNorm k))⁻¹ • k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.sqNorm_smul`

```lean
theorem PhyslibQuantumOptics.sqNorm_smul.{u_2} {ι : Type u_2} [Fintype ι] (t : ℝ) (k : ι → ℝ) :
  PhyslibQuantumOptics.sqNorm (t • k) = t ^ 2 * PhyslibQuantumOptics.sqNorm k
```

### `PhyslibQuantumOptics.sqNorm_direction`

`direction k` lies on the Euclidean unit sphere whenever `k ≠ 0`.

```lean
theorem PhyslibQuantumOptics.sqNorm_direction.{u_2} {ι : Type u_2} [Fintype ι] {k : ι → ℝ} (hk : k ≠ 0) :
  PhyslibQuantumOptics.sqNorm (PhyslibQuantumOptics.direction k) = 1
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.direction_of_sqNorm_eq_one`

`direction` fixes unit vectors.

```lean
theorem PhyslibQuantumOptics.direction_of_sqNorm_eq_one.{u_2} {ι : Type u_2} [Fintype ι] {u : ι → ℝ}
  (hu : PhyslibQuantumOptics.sqNorm u = 1) : PhyslibQuantumOptics.direction u = u
```

Hypotheses:

- `hu : PhyslibQuantumOptics.sqNorm u = 1`

### `PhyslibQuantumOptics.direction_direction`

`direction` is idempotent off the origin.

```lean
theorem PhyslibQuantumOptics.direction_direction.{u_2} {ι : Type u_2} [Fintype ι] {k : ι → ℝ} (hk : k ≠ 0) :
  PhyslibQuantumOptics.direction (PhyslibQuantumOptics.direction k) =
    PhyslibQuantumOptics.direction k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.direction_smul_pos`

`direction` is invariant under positive radial scaling.

```lean
theorem PhyslibQuantumOptics.direction_smul_pos.{u_2} {ι : Type u_2} [Fintype ι] {t : ℝ} (ht : 0 < t)
  {k : ι → ℝ} (hk : k ≠ 0) :
  PhyslibQuantumOptics.direction (t • k) = PhyslibQuantumOptics.direction k
```

Hypotheses:

- `ht : 0 < t`
- `hk : k ≠ 0`

### `PhyslibQuantumOptics.farFieldExt`

**Degree-0 homogeneous extension of a far-field pattern.** For a far field given by the
Fourier transform of a bounded source sampled on the sphere of radius `κ`,
`F(k) := f̂(κ k/|k|)`.

```lean
def PhyslibQuantumOptics.farFieldExt.{u_1, u_2} {X : Type u_1} {ι : Type u_2} [MeasurableSpace X]
  [Fintype ι] (μ : MeasureTheory.Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (κ : ℝ) (k : ι → ℝ) : ℂ
```

Definition:

```lean
noncomputable def farFieldExt (μ : Measure X) (f : X → ℂ) (φ : X → ι → ℝ) (κ : ℝ)
    (k : ι → ℝ) : ℂ :=
  fourierBounded μ f φ (κ • direction k)
```

### `PhyslibQuantumOptics.farFieldExt_smul_pos`

`farFieldExt` is degree-0 homogeneous on positive rays.

```lean
theorem PhyslibQuantumOptics.farFieldExt_smul_pos.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ} {φ : X → ι → ℝ}
  {κ t : ℝ} (ht : 0 < t) {k : ι → ℝ} (hk : k ≠ 0) :
  PhyslibQuantumOptics.farFieldExt μ f φ κ (t • k) = PhyslibQuantumOptics.farFieldExt μ f φ κ k
```

Hypotheses:

- `ht : 0 < t`
- `hk : k ≠ 0`

### `PhyslibQuantumOptics.farFieldExt_direction`

`farFieldExt` depends only on the unit direction `direction k`.

```lean
theorem PhyslibQuantumOptics.farFieldExt_direction.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ} {φ : X → ι → ℝ} {κ : ℝ}
  {k : ι → ℝ} (hk : k ≠ 0) :
  PhyslibQuantumOptics.farFieldExt μ f φ κ (PhyslibQuantumOptics.direction k) =
    PhyslibQuantumOptics.farFieldExt μ f φ κ k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibQuantumOptics.analyticOnNhd_farFieldExt`

**Far fields are real-analytic off the origin.** The homogeneous extension of the far field of a bounded, integrable
source is real-analytic on `ℝⁿ \ {0}`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_farFieldExt.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) (κ : ℝ) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.farFieldExt μ f φ κ) {0}ᶜ
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.analyticOnNhd_farFieldExt_euclidean`

The same on Euclidean space, where `direction` is literally `k / ‖k‖`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_farFieldExt_euclidean.{u_1, u_2} {X : Type u_1} {ι : Type u_2}
  [MeasurableSpace X] [Fintype ι] {μ : MeasureTheory.Measure X} {f : X → ℂ}
  (hf : MeasureTheory.Integrable f μ) {φ : X → ι → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ μ)
  {R : ℝ} (hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R) (κ : ℝ) :
  AnalyticOnNhd ℝ (fun k => PhyslibQuantumOptics.farFieldExt μ f φ κ ((EuclideanSpace.equiv ι ℝ) k))
    {0}ᶜ
```

Hypotheses:

- `hf : MeasureTheory.Integrable f μ`
- `hφ : MeasureTheory.AEStronglyMeasurable φ μ`
- `hR : ∀ᵐ (x : X) ∂μ, ‖φ x‖ ≤ R`

### `PhyslibQuantumOptics.sqrt_sqNorm_eq_norm`

```lean
theorem PhyslibQuantumOptics.sqrt_sqNorm_eq_norm.{u_2} {ι : Type u_2} [Fintype ι] (k : EuclideanSpace ℝ ι) :
  √(PhyslibQuantumOptics.sqNorm ((EuclideanSpace.equiv ι ℝ) k)) = ‖k‖
```

### `PhyslibQuantumOptics.farFieldExt_eqOn_of_eqOn_open`

**Aperture identity theorem for far fields of bounded sources** (`n ≥ 2`). If two such
far fields are proportional on a nonempty open cone of directions, they are proportional in
every direction. The two sources are independent: different measure spaces, supports, bounding
radii and sampling radii `κ₁`, `κ₂` are allowed.

```lean
theorem PhyslibQuantumOptics.farFieldExt_eqOn_of_eqOn_open.{u_2, u_3, u_4} {ι : Type u_2} [Fintype ι]
  (hn : 1 < Module.rank ℝ (ι → ℝ)) {X₁ : Type u_3} {X₂ : Type u_4} [MeasurableSpace X₁]
  [MeasurableSpace X₂] {μ₁ : MeasureTheory.Measure X₁} {μ₂ : MeasureTheory.Measure X₂} {f₁ : X₁ → ℂ}
  {f₂ : X₂ → ℂ} (hf₁ : MeasureTheory.Integrable f₁ μ₁) (hf₂ : MeasureTheory.Integrable f₂ μ₂)
  {φ₁ : X₁ → ι → ℝ} {φ₂ : X₂ → ι → ℝ} (hφ₁ : MeasureTheory.AEStronglyMeasurable φ₁ μ₁)
  (hφ₂ : MeasureTheory.AEStronglyMeasurable φ₂ μ₂) {R₁ R₂ : ℝ} (hR₁ : ∀ᵐ (x : X₁) ∂μ₁, ‖φ₁ x‖ ≤ R₁)
  (hR₂ : ∀ᵐ (x : X₂) ∂μ₂, ‖φ₂ x‖ ≤ R₂) (κ₁ κ₂ : ℝ) {U : Set (ι → ℝ)} (hU : IsOpen U)
  (hUne : U.Nonempty) (hU0 : U ⊆ {0}ᶜ) {c : ℂ}
  (h :
    Set.EqOn (PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁)
      (c • PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂) U) :
  Set.EqOn (PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁)
    (c • PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂) {0}ᶜ
```

Hypotheses:

- `hn : 1 < Module.rank ℝ (ι → ℝ)`
- `hf₁ : MeasureTheory.Integrable f₁ μ₁`
- `hf₂ : MeasureTheory.Integrable f₂ μ₂`
- `hφ₁ : MeasureTheory.AEStronglyMeasurable φ₁ μ₁`
- `hφ₂ : MeasureTheory.AEStronglyMeasurable φ₂ μ₂`
- `hR₁ : ∀ᵐ (x : X₁) ∂μ₁, ‖φ₁ x‖ ≤ R₁`
- `hR₂ : ∀ᵐ (x : X₂) ∂μ₂, ‖φ₂ x‖ ≤ R₂`
- `hU : IsOpen U`
- `hUne : U.Nonempty`
- `hU0 : U ⊆ {0}ᶜ`
- `h : Set.EqOn (PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁) (c • PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂) U`

### `PhyslibQuantumOptics.directionCone`

The open cone in `ℝⁿ \ {0}` generated by a subset `W` of the Euclidean unit sphere
`{u : ι → ℝ // sqNorm u = 1}`.

```lean
def PhyslibQuantumOptics.directionCone.{u_2} {ι : Type u_2} [Fintype ι]
  (W : Set { u // PhyslibQuantumOptics.sqNorm u = 1 }) : Set (ι → ℝ)
```

Definition:

```lean
noncomputable def directionCone (W : Set {u : ι → ℝ // sqNorm u = 1}) : Set (ι → ℝ) :=
  {k | ∃ hk : k ≠ 0, (⟨direction k, sqNorm_direction hk⟩ : {u : ι → ℝ // sqNorm u = 1}) ∈ W}
```

### `PhyslibQuantumOptics.directionCone_subset_compl_zero`

```lean
theorem PhyslibQuantumOptics.directionCone_subset_compl_zero.{u_2} {ι : Type u_2} [Fintype ι]
  (W : Set { u // PhyslibQuantumOptics.sqNorm u = 1 }) : PhyslibQuantumOptics.directionCone W ⊆ {0}ᶜ
```

### `PhyslibQuantumOptics.directionCone_nonempty`

```lean
theorem PhyslibQuantumOptics.directionCone_nonempty.{u_2} {ι : Type u_2} [Fintype ι]
  {W : Set { u // PhyslibQuantumOptics.sqNorm u = 1 }} (hW : W.Nonempty) :
  (PhyslibQuantumOptics.directionCone W).Nonempty
```

Hypotheses:

- `hW : W.Nonempty`

### `PhyslibQuantumOptics.isOpen_directionCone`

Lifting an open patch on the Euclidean unit sphere gives an open cone in `ℝⁿ \ {0}`.

```lean
theorem PhyslibQuantumOptics.isOpen_directionCone.{u_2} {ι : Type u_2} [Fintype ι]
  {W : Set { u // PhyslibQuantumOptics.sqNorm u = 1 }} (hW : IsOpen W) :
  IsOpen (PhyslibQuantumOptics.directionCone W)
```

Hypotheses:

- `hW : IsOpen W`

### `PhyslibQuantumOptics.farFieldExt_eqOn_of_eqOn_sphere_open`

**Sphere-patch aperture identity theorem for far fields of bounded sources** (`n ≥ 2`).
If two far fields are proportional on a nonempty open patch `W` of the unit sphere, they are
proportional on all of `ℝⁿ \ {0}` (and hence in every unit direction).

```lean
theorem PhyslibQuantumOptics.farFieldExt_eqOn_of_eqOn_sphere_open.{u_2, u_3, u_4} {ι : Type u_2} [Fintype ι]
  (hn : 1 < Module.rank ℝ (ι → ℝ)) {X₁ : Type u_3} {X₂ : Type u_4} [MeasurableSpace X₁]
  [MeasurableSpace X₂] {μ₁ : MeasureTheory.Measure X₁} {μ₂ : MeasureTheory.Measure X₂} {f₁ : X₁ → ℂ}
  {f₂ : X₂ → ℂ} (hf₁ : MeasureTheory.Integrable f₁ μ₁) (hf₂ : MeasureTheory.Integrable f₂ μ₂)
  {φ₁ : X₁ → ι → ℝ} {φ₂ : X₂ → ι → ℝ} (hφ₁ : MeasureTheory.AEStronglyMeasurable φ₁ μ₁)
  (hφ₂ : MeasureTheory.AEStronglyMeasurable φ₂ μ₂) {R₁ R₂ : ℝ} (hR₁ : ∀ᵐ (x : X₁) ∂μ₁, ‖φ₁ x‖ ≤ R₁)
  (hR₂ : ∀ᵐ (x : X₂) ∂μ₂, ‖φ₂ x‖ ≤ R₂) (κ₁ κ₂ : ℝ)
  {W : Set { u // PhyslibQuantumOptics.sqNorm u = 1 }} (hW : IsOpen W) (hWne : W.Nonempty) {c : ℂ}
  (h :
    ∀ u ∈ W,
      PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁ ↑u =
        c * PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂ ↑u) :
  Set.EqOn (PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁)
    (c • PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂) {0}ᶜ
```

Hypotheses:

- `hn : 1 < Module.rank ℝ (ι → ℝ)`
- `hf₁ : MeasureTheory.Integrable f₁ μ₁`
- `hf₂ : MeasureTheory.Integrable f₂ μ₂`
- `hφ₁ : MeasureTheory.AEStronglyMeasurable φ₁ μ₁`
- `hφ₂ : MeasureTheory.AEStronglyMeasurable φ₂ μ₂`
- `hR₁ : ∀ᵐ (x : X₁) ∂μ₁, ‖φ₁ x‖ ≤ R₁`
- `hR₂ : ∀ᵐ (x : X₂) ∂μ₂, ‖φ₂ x‖ ≤ R₂`
- `hW : IsOpen W`
- `hWne : W.Nonempty`
- `h : ∀ u ∈ W, PhyslibQuantumOptics.farFieldExt μ₁ f₁ φ₁ κ₁ ↑u = c * PhyslibQuantumOptics.farFieldExt μ₂ f₂ φ₂ κ₂ ↑u`
