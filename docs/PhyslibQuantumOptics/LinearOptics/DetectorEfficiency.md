# Detector efficiency and spectral filtering

Module `PhyslibQuantumOptics.LinearOptics.DetectorEfficiency`, source [`PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.lean`](../../../PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.lean).

## Model (assumptions, all explicit)

* **Two-photon detection (HOM).** A photon reaching output port `p` in internal mode `x` is
  registered with probability `η (p, x) ∈ [0, 1]`, independently of the other photon: an ideal
  detector behind a loss channel that passes amplitude `√η` and sends `√(1 - η)` to an undetected
  mode. The probability that both photons are registered in `(a, b)` is `η a η b |Ψ a b|²`, i.e.
  the coincidence probability of the filtered amplitude `detFilter η Ψ`. A mode-dependent `η` is a
  spectral (or spatial, polarisation) filter.
* **Single-photon detection (ZWM).** A linear map `F` on the internal space (the amplitude filter,
  e.g. `√E` for a detector POVM element `E`) in front of the bucket detector; the count rate is
  `‖F (output)‖²`. Uniform efficiency `η` is `F = √η · id`.

## Results

* `normSq_detFilter`, `detected_add_undetected` : the filter gives `η a η b |Ψ a b|²`, and the
  four detected/lost branches add up to `|Ψ a b|²`.
* `coincProb_detFilter_le` : detection never adds coincidences (`η ≤ 1`).
* `coincProb_detFilter_port` : port-only efficiencies `η₀, η₁` scale coincidences by `η₀ η₁`.
* `coincProb_hom_efficiency`, `hom_visibility_efficiency` : HOM with detector efficiencies
  `η₀, η₁`: `P_c = η₀ η₁ ((T² + R²)‖Φ‖² - 2RT Re⟪Φ, SΦ⟫)`, and the visibility is unchanged.
* `detFilter_twoPhotonOutGen`, `detFilter_inputState` : a port-independent mode filter commutes
  with any mode-diagonal two-port and moves onto the biphoton, `Φ x y ↦ √η x √η y Φ x y`.
* `coincProb_hom_filtered`, `hom_visibility_filtered` : spectral filtering in HOM: with
  `ψₖ = √η · φₖ`, `P_c = (T² + R²)‖ψ₀‖²‖ψ₁‖² - 2RT |⟪ψ₀, ψ₁⟫|²`, visibility
  `2RT/(T² + R²) · |𝒪(ψ₀, ψ₁)|²`: the overlap of the *filtered* modes.
* `BeamSplitter.output_map`, `zwmState_map` : in ZWM the filter moves onto the pair states.
* `visibility_balanced_general` : 50:50, `|α| = |β|`, any norms: `V = 2|⟪φ₀, φ₁⟫| / (‖φ₀‖² + ‖φ₁‖²)`.
* `visibility_balanced_filtered` : with a filter `F`, `V = 2|⟪Fφ₀, Fφ₁⟫| / (‖Fφ₀‖² + ‖Fφ₁‖²)`.
* `visibility_efficiency` : uniform efficiency `η > 0` scales the fringe and leaves `V` unchanged.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.detFilter`

Detected branch of a two-photon amplitude: each photon passes with amplitude `√η`.

```lean
def PhyslibQuantumOptics.detFilter.{u_1} {ι : Type u_1} (η : Fin 2 × ι → ℝ)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : PhyslibQuantumOptics.TwoPhoton ι
```

Definition:

```lean
noncomputable def detFilter (η : Fin 2 × ι → ℝ) (Ψ : TwoPhoton ι) : TwoPhoton ι :=
  fun a b => ((Real.sqrt (η a) * Real.sqrt (η b) : ℝ) : ℂ) * Ψ a b
```

### `PhyslibQuantumOptics.normSq_detFilter`

```lean
theorem PhyslibQuantumOptics.normSq_detFilter.{u_1} {ι : Type u_1} (η : Fin 2 × ι → ℝ)
  (hη : ∀ (a : Fin 2 × ι), 0 ≤ η a) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) (a b : Fin 2 × ι) :
  Complex.normSq (PhyslibQuantumOptics.detFilter η Ψ a b) = η a * η b * Complex.normSq (Ψ a b)
```

Hypotheses:

- `hη : ∀ (a : Fin 2 × ι), 0 ≤ η a`

### `PhyslibQuantumOptics.detected_add_undetected`

Completeness of the loss model: the four branches (both detected, one lost, both lost) carry
probabilities `η a η b`, `η a (1 - η b)`, `(1 - η a) η b`, `(1 - η a)(1 - η b)` that add to one.

```lean
theorem PhyslibQuantumOptics.detected_add_undetected.{u_1} {ι : Type u_1} (η : Fin 2 × ι → ℝ)
  (hη : ∀ (a : Fin 2 × ι), 0 ≤ η a) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) (a b : Fin 2 × ι) :
  Complex.normSq (PhyslibQuantumOptics.detFilter η Ψ a b) +
      (η a * (1 - η b) + (1 - η a) * η b + (1 - η a) * (1 - η b)) * Complex.normSq (Ψ a b) =
    Complex.normSq (Ψ a b)
```

Hypotheses:

- `hη : ∀ (a : Fin 2 × ι), 0 ≤ η a`

### `PhyslibQuantumOptics.coincProb_detFilter_le`

Detection never adds coincidences.

```lean
theorem PhyslibQuantumOptics.coincProb_detFilter_le.{u_1} {ι : Type u_1} [Fintype ι] (η : Fin 2 × ι → ℝ)
  (hη : ∀ (a : Fin 2 × ι), 0 ≤ η a) (hη1 : ∀ (a : Fin 2 × ι), η a ≤ 1)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.coincProb (PhyslibQuantumOptics.detFilter η Ψ) ≤
    PhyslibQuantumOptics.coincProb Ψ
```

Hypotheses:

- `hη : ∀ (a : Fin 2 × ι), 0 ≤ η a`
- `hη1 : ∀ (a : Fin 2 × ι), η a ≤ 1`

### `PhyslibQuantumOptics.coincProb_detFilter_port`

Port-only efficiencies `η₀`, `η₁`: coincidences scale by `η₀ η₁`.

```lean
theorem PhyslibQuantumOptics.coincProb_detFilter_port.{u_1} {ι : Type u_1} [Fintype ι] (c : Fin 2 → ℝ)
  (hc : ∀ (p : Fin 2), 0 ≤ c p) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.coincProb (PhyslibQuantumOptics.detFilter (fun a => c a.1) Ψ) =
    c 0 * c 1 * PhyslibQuantumOptics.coincProb Ψ
```

Hypotheses:

- `hc : ∀ (p : Fin 2), 0 ≤ c p`

### `PhyslibQuantumOptics.coincProb_hom_efficiency`

**HOM with detector efficiencies** `η₀` (port `0`) and `η₁` (port `1`).

```lean
theorem PhyslibQuantumOptics.coincProb_hom_efficiency.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) (η₀ η₁ : ℝ) (h₀ : 0 ≤ η₀) (h₁ : 0 ≤ η₁) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.detFilter (fun a => ![η₀, η₁] a.1)
        (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ))) =
    η₀ * η₁ *
      ((B.T ^ 2 + B.R ^ 2) * PhyslibQuantumOptics.normSqAmp Φ -
        2 * B.R * B.T * (PhyslibQuantumOptics.swapInner Φ).re)
```

Hypotheses:

- `h₀ : 0 ≤ η₀`
- `h₁ : 0 ≤ η₁`

### `PhyslibQuantumOptics.hom_visibility_efficiency`

**Detector efficiency does not change the HOM visibility**: the reference rate of orthogonal
photons is scaled by the same `η₀ η₁`.

```lean
theorem PhyslibQuantumOptics.hom_visibility_efficiency.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) (η₀ η₁ : ℝ) (hη₀ : 0 < η₀) (hη₁ : 0 < η₁) :
  (η₀ * η₁ * (B.T ^ 2 + B.R ^ 2) -
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.detFilter (fun a => ![η₀, η₁] a.1)
            (PhyslibQuantumOptics.twoPhotonOut B
              (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)))) /
      (η₀ * η₁ * (B.T ^ 2 + B.R ^ 2)) =
    2 * B.R * B.T / (B.T ^ 2 + B.R ^ 2) * ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`
- `hη₀ : 0 < η₀`
- `hη₁ : 0 < η₁`

### `PhyslibQuantumOptics.detFilter_twoPhotonOutGen`

A port-independent mode filter commutes with any mode-diagonal two-port.

```lean
theorem PhyslibQuantumOptics.detFilter_twoPhotonOutGen.{u_1} {ι : Type u_1} (e : ι → ℝ)
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.detFilter (fun a => e a.2) (PhyslibQuantumOptics.twoPhotonOutGen M Ψ) =
    PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.detFilter (fun a => e a.2) Ψ)
```

### `PhyslibQuantumOptics.detFilter_inputState`

On the input, the filter acts on the biphoton: `Φ x y ↦ √η x √η y Φ x y`.

```lean
theorem PhyslibQuantumOptics.detFilter_inputState.{u_1} {ι : Type u_1} (e : ι → ℝ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.detFilter (fun a => e a.2) (PhyslibQuantumOptics.inputState Φ) =
    PhyslibQuantumOptics.inputState fun x y => ↑(√(e x) * √(e y)) * Φ x y
```

### `PhyslibQuantumOptics.coincProb_hom_filtered`

**HOM with spectral filtering.** Identical filters `η(x)` in front of both detectors, product
input `φ₀ ⊗ φ₁`; write `ψₖ x = √η x · φₖ x` for the filtered modes. Then
`P_c = (T² + R²) ‖ψ₀‖² ‖ψ₁‖² - 2RT |⟪ψ₀, ψ₁⟫|²`.

```lean
theorem PhyslibQuantumOptics.coincProb_hom_filtered.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (e : ι → ℝ) (φ₀ φ₁ ψ₀ ψ₁ : EuclideanSpace ℂ ι)
  (hψ₀ : ∀ (x : ι), ψ₀.ofLp x = ↑√(e x) * φ₀.ofLp x)
  (hψ₁ : ∀ (x : ι), ψ₁.ofLp x = ↑√(e x) * φ₁.ofLp x) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.detFilter (fun a => e a.2)
        (PhyslibQuantumOptics.twoPhotonOut B
          (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y))) =
    (B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2) - 2 * B.R * B.T * ‖inner ℂ ψ₀ ψ₁‖ ^ 2
```

Hypotheses:

- `hψ₀ : ∀ (x : ι), ψ₀.ofLp x = ↑√(e x) * φ₀.ofLp x`
- `hψ₁ : ∀ (x : ι), ψ₁.ofLp x = ↑√(e x) * φ₁.ofLp x`

### `PhyslibQuantumOptics.hom_visibility_filtered`

**Filtered HOM visibility** `= 2RT/(T² + R²) · |𝒪(ψ₀, ψ₁)|²`, the normalised overlap of the
filtered modes, relative to the filtered rate of orthogonal photons `(T² + R²)‖ψ₀‖²‖ψ₁‖²`.

```lean
theorem PhyslibQuantumOptics.hom_visibility_filtered.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (e : ι → ℝ) (φ₀ φ₁ ψ₀ ψ₁ : EuclideanSpace ℂ ι)
  (hψ₀ : ∀ (x : ι), ψ₀.ofLp x = ↑√(e x) * φ₀.ofLp x)
  (hψ₁ : ∀ (x : ι), ψ₁.ofLp x = ↑√(e x) * φ₁.ofLp x) (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) :
  ((B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2) -
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.detFilter (fun a => e a.2)
            (PhyslibQuantumOptics.twoPhotonOut B
              (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)))) /
      ((B.T ^ 2 + B.R ^ 2) * (‖ψ₀‖ ^ 2 * ‖ψ₁‖ ^ 2)) =
    2 * B.R * B.T / (B.T ^ 2 + B.R ^ 2) * ‖PhyslibQuantumOptics.overlap ψ₀ ψ₁‖ ^ 2
```

Hypotheses:

- `hψ₀ : ∀ (x : ι), ψ₀.ofLp x = ↑√(e x) * φ₀.ofLp x`
- `hψ₁ : ∀ (x : ι), ψ₁.ofLp x = ↑√(e x) * φ₁.ofLp x`
- `h₀ : ψ₀ ≠ 0`
- `h₁ : ψ₁ ≠ 0`

### `PhyslibQuantumOptics.BeamSplitter.output_map`

A linear filter in front of the detector moves onto the port amplitudes.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.output_map.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (F : H →ₗ[ℂ] H) (ψ : Fin 2 → H)
  (q : Fin 2) : F (B.output ψ q) = B.output (fun p => F (ψ p)) q
```

### `PhyslibQuantumOptics.zwmState_map`

... and from there onto the pair states.

```lean
theorem PhyslibQuantumOptics.zwmState_map.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (F : H →ₗ[ℂ] H) (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) :
  (fun p => F (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ p)) =
    PhyslibQuantumOptics.zwmState α β (F φ₀) (F φ₁) θ
```

### `PhyslibQuantumOptics.detProb_filtered`

Filtered count rate in port `0`: `‖F(output)‖² = P(θ)` for the filtered pair states.

```lean
theorem PhyslibQuantumOptics.detProb_filtered.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (F : H →ₗ[ℂ] H) (α β : ℂ)
  (φ₀ φ₁ : H) (θ : ℝ) :
  ‖F (B.output (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0)‖ ^ 2 =
    B.detProb (PhyslibQuantumOptics.zwmState α β (F φ₀) (F φ₁) θ) 0
```

### `PhyslibQuantumOptics.visibility_balanced_general`

**ZWM, 50:50, any norms.** `|α| = |β| ≠ 0`: `V = 2|⟪φ₀, φ₁⟫| / (‖φ₀‖² + ‖φ₁‖²)`. Unequal
intensities (`‖φ₀‖ ≠ ‖φ₁‖`) lower the visibility below `|𝒪|`.

```lean
theorem PhyslibQuantumOptics.visibility_balanced_general.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0) =
    2 * ‖inner ℂ φ₀ φ₁‖ / (‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2)
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`

### `PhyslibQuantumOptics.visibility_balanced_filtered`

**ZWM with a filter `F` in front of the detector** (50:50, `|α| = |β|`):
`V = 2|⟪Fφ₀, Fφ₁⟫| / (‖Fφ₀‖² + ‖Fφ₁‖²)`.

```lean
theorem PhyslibQuantumOptics.visibility_balanced_filtered.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (F : H →ₗ[ℂ] H) (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      ‖F (PhyslibQuantumOptics.balanced.output (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0)‖ ^
        2) =
    2 * ‖inner ℂ (F φ₀) (F φ₁)‖ / (‖F φ₀‖ ^ 2 + ‖F φ₁‖ ^ 2)
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`

### `PhyslibQuantumOptics.visibility_efficiency`

**Uniform detector efficiency leaves the ZWM visibility unchanged.**

```lean
theorem PhyslibQuantumOptics.visibility_efficiency.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) (η : ℝ)
  (hη : 0 < η) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      η * B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0) =
    PhyslibQuantumOptics.fringeVisibility fun θ =>
      B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0
```

Hypotheses:

- `hη : 0 < η`
