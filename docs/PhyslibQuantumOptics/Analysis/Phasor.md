# Analyticity of source-free Maxwell phasors

Module `PhyslibQuantumOptics.Analysis.Phasor`, source [`PhyslibQuantumOptics/Analysis/Phasor.lean`](../../../PhyslibQuantumOptics/Analysis/Phasor.lean).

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

### `PhyslibQuantumOptics.phasorComponent`

A Cartesian component of a complex phasor, in Euclidean spatial coordinates.

```lean
def PhyslibQuantumOptics.phasorComponent (F : MaxwellHelmholtz.VectorField) (a : Fin 3)
  (x : EuclideanSpace ℝ (Fin 3)) : ℂ
```

Definition:

```lean
def phasorComponent (F : VectorField) (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  F x.ofLp a
```

### `PhyslibQuantumOptics.laplacian_phasorComponent`

At a `C²` point the Cartesian component of Lean4EM's vector Laplacian is
the Euclidean Laplacian of the corresponding component.

```lean
theorem PhyslibQuantumOptics.laplacian_phasorComponent {F : MaxwellHelmholtz.VectorField} {a : Fin 3}
  {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp) :
  Laplacian.laplacian (PhyslibQuantumOptics.phasorComponent F a) x =
    MaxwellHelmholtz.vectorLaplacian F x.ofLp a
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp`

### `PhyslibQuantumOptics.helmholtz_phasorComponent`

The scalar Helmholtz equation for one component. The squared wave number
`q` is a nonnegative real embedded in the complex coefficients of Lean4EM.

```lean
theorem PhyslibQuantumOptics.helmholtz_phasorComponent {F : MaxwellHelmholtz.VectorField} {a : Fin 3}
  {x : EuclideanSpace ℝ (Fin 3)} {q : ℝ} (hq : 0 ≤ q) (hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp)
  (heq : MaxwellHelmholtz.vectorLaplacian F x.ofLp + ↑q • F x.ofLp = 0) :
  Laplacian.laplacian (PhyslibQuantumOptics.phasorComponent F a) x +
      √q ^ 2 • PhyslibQuantumOptics.phasorComponent F a x =
    0
```

Hypotheses:

- `hq : 0 ≤ q`
- `hf : ContDiffAt ℝ 2 (fun y => F y a) x.ofLp`
- `heq : MaxwellHelmholtz.vectorLaplacian F x.ofLp + ↑q • F x.ofLp = 0`

### `PhyslibQuantumOptics.analyticOnNhd_phasorComponent`

A component of a vector Helmholtz solution is real-analytic on any open set
where it is `C²` and the equation holds with a constant nonnegative real coefficient.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_phasorComponent {F : MaxwellHelmholtz.VectorField} {a : Fin 3}
  {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {q : ℝ} (hq : 0 ≤ q)
  (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => F y a) x.ofLp)
  (heq : ∀ x ∈ Ω, MaxwellHelmholtz.vectorLaplacian F x.ofLp + ↑q • F x.ofLp = 0) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.phasorComponent F a) Ω
```

Hypotheses:

- `hΩ : IsOpen Ω`
- `hq : 0 ≤ q`
- `hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y => F y a) x.ofLp`
- `heq : ∀ x ∈ Ω, MaxwellHelmholtz.vectorLaplacian F x.ofLp + ↑q • F x.ofLp = 0`

### `PhyslibQuantumOptics.analyticOnNhd_electricComponent`

Electric components are real-analytic on `Ω` when `E` is componentwise `C²`
everywhere and each component of `H` is differentiable on the open set `Ω`.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_electricComponent {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem) (hΩ : IsOpen Ω)
  (hE : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.E y)
  (hH : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.H y i) x.ofLp) (a : Fin 3) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.phasorComponent M.E a) Ω
```

Hypotheses:

- `hΩ : IsOpen Ω`
- `hE : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.E y`
- `hH : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.H y i) x.ofLp`

### `PhyslibQuantumOptics.analyticOnNhd_magneticComponent`

Magnetic components obey the same conclusion with the regularity assumptions
on `E` and `H` interchanged.

```lean
theorem PhyslibQuantumOptics.analyticOnNhd_magneticComponent {Ω : Set (EuclideanSpace ℝ (Fin 3))}
  (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem) (hΩ : IsOpen Ω)
  (hH : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.H y)
  (hE : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.E y i) x.ofLp) (a : Fin 3) :
  AnalyticOnNhd ℝ (PhyslibQuantumOptics.phasorComponent M.H a) Ω
```

Hypotheses:

- `hΩ : IsOpen Ω`
- `hH : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.H y`
- `hE : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.E y i) x.ofLp`

### `PhyslibQuantumOptics.eqOn_zero_electricComponent`

On a connected open set an electric phasor component vanishing near one
point vanishes everywhere, under the same regularity as for analyticity.

```lean
theorem PhyslibQuantumOptics.eqOn_zero_electricComponent {a : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}
  {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem) (hΩ : IsOpen Ω)
  (hc : IsPreconnected Ω)
  (hE : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.E y)
  (hH : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.H y i) x.ofLp) (hx : x ∈ Ω)
  (h0 : PhyslibQuantumOptics.phasorComponent M.E a =ᶠ[nhds x] 0) :
  Set.EqOn (PhyslibQuantumOptics.phasorComponent M.E a) 0 Ω
```

Hypotheses:

- `hΩ : IsOpen Ω`
- `hc : IsPreconnected Ω`
- `hE : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.E y`
- `hH : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.H y i) x.ofLp`
- `hx : x ∈ Ω`
- `h0 : PhyslibQuantumOptics.phasorComponent M.E a =ᶠ[nhds x] 0`

### `PhyslibQuantumOptics.eqOn_zero_magneticComponent`

The corresponding continuation result for a magnetic component.

```lean
theorem PhyslibQuantumOptics.eqOn_zero_magneticComponent {a : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}
  {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : MaxwellHelmholtz.FreeSpaceMaxwellSystem) (hΩ : IsOpen Ω)
  (hc : IsPreconnected Ω)
  (hH : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.H y)
  (hE : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.E y i) x.ofLp) (hx : x ∈ Ω)
  (h0 : PhyslibQuantumOptics.phasorComponent M.H a =ᶠ[nhds x] 0) :
  Set.EqOn (PhyslibQuantumOptics.phasorComponent M.H a) 0 Ω
```

Hypotheses:

- `hΩ : IsOpen Ω`
- `hc : IsPreconnected Ω`
- `hH : ∀ (y : MaxwellHelmholtz.Space), MaxwellHelmholtz.ComponentwiseContDiffAt 2 M.H y`
- `hE : ∀ x ∈ Ω, ∀ (i : Fin 3), DifferentiableAt ℝ (fun y => M.E y i) x.ofLp`
- `hx : x ∈ Ω`
- `h0 : PhyslibQuantumOptics.phasorComponent M.H a =ᶠ[nhds x] 0`
