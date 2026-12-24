# Free-space Helmholtz equation: analyticity and unique continuation

Module `PhyslibQuantumOptics.Analysis.Helmholtz`, source [`PhyslibQuantumOptics/Analysis/Helmholtz.lean`](../../../PhyslibQuantumOptics/Analysis/Helmholtz.lean).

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

### `PhyslibQuantumOptics.laplacian_comp_clm_apply`

Laplacian of `w ∘ L` for a continuous linear map `L` (not necessarily invertible), at a
point where `w` is `C²` on an open neighbourhood of `L p`.

```lean
theorem PhyslibQuantumOptics.laplacian_comp_clm_apply.{u_1, u_2, u_3, u_4} {E' : Type u_1} {G : Type u_2}
  {F : Type u_3} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E' →L[ℝ] G)
  {w : G → F} {U : Set G} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) {p : E'} (hp : L p ∈ U)
  {ι : Type u_4} [Fintype ι] (b : OrthonormalBasis ι ℝ E') :
  Laplacian.laplacian (w ∘ ⇑L) p = ∑ i, (iteratedFDeriv ℝ 2 w (L p)) ![L (b i), L (b i)]
```

Hypotheses:

- `[FiniteDimensional ℝ E']`
- `hU : IsOpen U`
- `hw : ContDiffOn ℝ 2 w U`
- `hp : L p ∈ U`

### `PhyslibQuantumOptics.pfst`

First coordinate `E × ℝ → E` of the `L²` product.

```lean
abbrev PhyslibQuantumOptics.pfst.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
  WithLp 2 (E × ℝ) →L[ℝ] E
```

Definition:

```lean
noncomputable abbrev pfst : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
```

### `PhyslibQuantumOptics.psnd`

Second coordinate `E × ℝ → ℝ` of the `L²` product.

```lean
abbrev PhyslibQuantumOptics.psnd.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
  WithLp 2 (E × ℝ) →L[ℝ] ℝ
```

Definition:

```lean
noncomputable abbrev psnd : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
```

### `PhyslibQuantumOptics.prodBasis`

The orthonormal basis of `E × ℝ` used below.

```lean
abbrev PhyslibQuantumOptics.prodBasis.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] :
  OrthonormalBasis (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ ℝ)) ℝ (WithLp 2 (E × ℝ))
```

Definition:

```lean
noncomputable abbrev prodBasis :
    OrthonormalBasis (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ ℝ)) ℝ (WithLp 2 (E × ℝ)) :=
  (stdOrthonormalBasis ℝ E).prod (stdOrthonormalBasis ℝ ℝ)
```

### `PhyslibQuantumOptics.iteratedFDeriv_two_zero`

```lean
theorem PhyslibQuantumOptics.iteratedFDeriv_two_zero.{u_2, u_3} {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type u_3} [NormedAddCommGroup G] [NormedSpace ℝ G] (w : G → F) (x : G) :
  (iteratedFDeriv ℝ 2 w x) ![0, 0] = 0
```

### `PhyslibQuantumOptics.laplacian_comp_pfst`

`Δ (w ∘ fst) = (Δ w) ∘ fst`.

```lean
theorem PhyslibQuantumOptics.laplacian_comp_pfst.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : E → F} {U : Set E} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
  {p : WithLp 2 (E × ℝ)} (hp : PhyslibQuantumOptics.pfst p ∈ U) :
  Laplacian.laplacian (w ∘ ⇑PhyslibQuantumOptics.pfst) p =
    Laplacian.laplacian w (PhyslibQuantumOptics.pfst p)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hU : IsOpen U`
- `hw : ContDiffOn ℝ 2 w U`
- `hp : PhyslibQuantumOptics.pfst p ∈ U`

### `PhyslibQuantumOptics.laplacian_comp_psnd`

`Δ (φ ∘ snd) = φ'' ∘ snd`.

```lean
theorem PhyslibQuantumOptics.laplacian_comp_psnd.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : ℝ → F} (hφ : ContDiff ℝ 2 φ) (p : WithLp 2 (E × ℝ)) :
  Laplacian.laplacian (φ ∘ ⇑PhyslibQuantumOptics.psnd) p =
    iteratedDeriv 2 φ (PhyslibQuantumOptics.psnd p)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hφ : ContDiff ℝ 2 φ`

### `PhyslibQuantumOptics.pfst_gradient_comp_psnd`

The gradient of a function of `t` alone has no `E`-component.

```lean
theorem PhyslibQuantumOptics.pfst_gradient_comp_psnd.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (p : WithLp 2 (E × ℝ))
  (hφ : DifferentiableAt ℝ φ (PhyslibQuantumOptics.psnd p)) :
  PhyslibQuantumOptics.pfst (gradient (φ ∘ ⇑PhyslibQuantumOptics.psnd) p) = 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hφ : DifferentiableAt ℝ φ (PhyslibQuantumOptics.psnd p)`

### `PhyslibQuantumOptics.helmholtzLift`

The harmonic lift `v(x, t) = e^{κt} u(x)` of a solution of `Δu + κ²u = 0`.

```lean
def PhyslibQuantumOptics.helmholtzLift.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : ℝ) (u : E → F) :
  WithLp 2 (E × ℝ) → F
```

Definition:

```lean
noncomputable def helmholtzLift (κ : ℝ) (u : E → F) : WithLp 2 (E × ℝ) → F :=
  fun p => Real.exp (κ * psnd p) • u (pfst p)
```

### `PhyslibQuantumOptics.laplacian_helmholtzLift`

`Δ (e^{κt} u(x)) = e^{κt} (Δu + κ²u)(x)`.

```lean
theorem PhyslibQuantumOptics.laplacian_helmholtzLift.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {κ : ℝ} {u : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
  {p : WithLp 2 (E × ℝ)} (hp : PhyslibQuantumOptics.pfst p ∈ Ω) :
  Laplacian.laplacian (PhyslibQuantumOptics.helmholtzLift κ u) p =
    Real.exp (κ * PhyslibQuantumOptics.psnd p) •
      (Laplacian.laplacian u (PhyslibQuantumOptics.pfst p) +
        κ ^ 2 • u (PhyslibQuantumOptics.pfst p))
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hΩ : IsOpen Ω`
- `hu : ContDiffOn ℝ 2 u Ω`
- `hp : PhyslibQuantumOptics.pfst p ∈ Ω`

### `PhyslibQuantumOptics.analyticOnNhd_of_helmholtz`

**Free-space Helmholtz solutions are real-analytic.**

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_of_helmholtz.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {κ : ℝ} {u : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
  (hu : ContDiffOn ℝ 2 u Ω) (hH : ∀ x ∈ Ω, Laplacian.laplacian u x + κ ^ 2 • u x = 0) :
  AnalyticOnNhd ℝ u Ω
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[FiniteDimensional ℝ F]`
- `hΩ : IsOpen Ω`
- `hu : ContDiffOn ℝ 2 u Ω`
- `hH : ∀ x ∈ Ω, Laplacian.laplacian u x + κ ^ 2 • u x = 0`

### `PhyslibQuantumOptics.eqOn_zero_of_helmholtz`

**Unique continuation for the free-space Helmholtz equation.** A `C²` solution of
`Δu + κ²u = 0` on a connected open set that vanishes near one point vanishes everywhere on it.

```lean
theorem PhyslibQuantumOptics.eqOn_zero_of_helmholtz.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {κ : ℝ} {u : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
  (hΩc : IsPreconnected Ω) (hu : ContDiffOn ℝ 2 u Ω)
  (hH : ∀ x ∈ Ω, Laplacian.laplacian u x + κ ^ 2 • u x = 0) {z : E} (hz : z ∈ Ω)
  (h0 : u =ᶠ[nhds z] 0) : Set.EqOn u 0 Ω
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[FiniteDimensional ℝ F]`
- `hΩ : IsOpen Ω`
- `hΩc : IsPreconnected Ω`
- `hu : ContDiffOn ℝ 2 u Ω`
- `hH : ∀ x ∈ Ω, Laplacian.laplacian u x + κ ^ 2 • u x = 0`
- `hz : z ∈ Ω`
- `h0 : u =ᶠ[nhds z] 0`
