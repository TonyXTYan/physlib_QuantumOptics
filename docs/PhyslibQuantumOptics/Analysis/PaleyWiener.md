# One-dimensional Paley–Wiener: analyticity of Fourier transforms of compact profiles

Module `PhyslibQuantumOptics.Analysis.PaleyWiener`, source [`PhyslibQuantumOptics/Analysis/PaleyWiener.lean`](../../../PhyslibQuantumOptics/Analysis/PaleyWiener.lean).

For `f` integrable on `[-R, R]`, the transform `F(ω) = ∫_{-R}^{R} f(z) e^{iωz} dz` extends to
an entire function of `ω ∈ ℂ`; hence `F` is real-analytic on `ℝ`. Mathlib (v4.36) has no
statement of this; it is proved here from differentiation under the integral sign and
Cauchy's theorem (`Differentiable.analyticAt`).

Use: wherever an amplitude is, along one variable, the Fourier transform of a compactly
supported profile (e.g. the phase-matching function of a medium of finite length, as a function
of the phase mismatch), the identity theorem applies: equality on a nonempty open band of
frequencies forces equality everywhere (`eq_of_eqOn_interval`). The several-variable version is
`PhyslibQuantumOptics.Analysis.FourierAnalytic`.

Candidate for the Physlib fork: `differentiable_fourierCompact`,
`analyticAt_fourierCompact`.

### `PhyslibQuantumOptics.fourierCompact`

`∫_{[-R,R]} f(z) e^{iwz} dz` for complex `w`.

```lean
def PhyslibQuantumOptics.fourierCompact (f : ℝ → ℂ) (R : ℝ) (w : ℂ) : ℂ
```

Definition:

```lean
noncomputable def fourierCompact (f : ℝ → ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  ∫ z in Icc (-R) R, f z * cexp (I * w * z)
```

### `PhyslibQuantumOptics.norm_cexp_I_mul_le`

```lean
theorem PhyslibQuantumOptics.norm_cexp_I_mul_le {w : ℂ} {z R : ℝ} (hz : z ∈ Set.Icc (-R) R) :
  ‖Complex.exp (Complex.I * w * ↑z)‖ ≤ Real.exp (‖w‖ * R)
```

Hypotheses:

- `hz : z ∈ Set.Icc (-R) R`

### `PhyslibQuantumOptics.differentiable_fourierCompact`

The compact-support Fourier transform is entire.

```lean
theorem PhyslibQuantumOptics.differentiable_fourierCompact {f : ℝ → ℂ} {R : ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Icc (-R) R) MeasureTheory.volume) :
  Differentiable ℂ (PhyslibQuantumOptics.fourierCompact f R)
```

Hypotheses:

- `hf : MeasureTheory.IntegrableOn f (Set.Icc (-R) R) MeasureTheory.volume`

### `PhyslibQuantumOptics.analyticAt_fourierCompact`

Real-analyticity of `ω ↦ ∫_{[-R,R]} f(z) e^{iωz} dz` on `ℝ`.

```lean
theorem PhyslibQuantumOptics.analyticAt_fourierCompact {f : ℝ → ℂ} {R : ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Icc (-R) R) MeasureTheory.volume) (ω : ℝ) :
  AnalyticAt ℝ (fun ω => PhyslibQuantumOptics.fourierCompact f R ↑ω) ω
```

Hypotheses:

- `hf : MeasureTheory.IntegrableOn f (Set.Icc (-R) R) MeasureTheory.volume`

### `PhyslibQuantumOptics.eq_of_eqOn_interval`

**Identity theorem for compact-profile transforms.** If two such
transforms (supports `[-R₁, R₁]`, `[-R₂, R₂]`) satisfy `F₁ = c F₂` on a nonempty open set of frequencies (a spectral filter's
pass band), then `F₁ = c F₂` everywhere.

```lean
theorem PhyslibQuantumOptics.eq_of_eqOn_interval {f₁ f₂ : ℝ → ℂ} {R₁ R₂ : ℝ}
  (h₁ : MeasureTheory.IntegrableOn f₁ (Set.Icc (-R₁) R₁) MeasureTheory.volume)
  (h₂ : MeasureTheory.IntegrableOn f₂ (Set.Icc (-R₂) R₂) MeasureTheory.volume) {U : Set ℝ}
  (hU : IsOpen U) (hUne : U.Nonempty) {c : ℂ}
  (hEq :
    Set.EqOn (fun ω => PhyslibQuantumOptics.fourierCompact f₁ R₁ ↑ω)
      (fun ω => c * PhyslibQuantumOptics.fourierCompact f₂ R₂ ↑ω) U)
  (ω : ℝ) :
  PhyslibQuantumOptics.fourierCompact f₁ R₁ ↑ω = c * PhyslibQuantumOptics.fourierCompact f₂ R₂ ↑ω
```

Hypotheses:

- `h₁ : MeasureTheory.IntegrableOn f₁ (Set.Icc (-R₁) R₁) MeasureTheory.volume`
- `h₂ : MeasureTheory.IntegrableOn f₂ (Set.Icc (-R₂) R₂) MeasureTheory.volume`
- `hU : IsOpen U`
- `hUne : U.Nonempty`
- `hEq : Set.EqOn (fun ω => PhyslibQuantumOptics.fourierCompact f₁ R₁ ↑ω) (fun ω => c * PhyslibQuantumOptics.fourierCompact f₂ R₂ ↑ω) U`
