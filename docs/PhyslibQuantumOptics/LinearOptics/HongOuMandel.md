# Hong–Ou–Mandel interference

Module `PhyslibQuantumOptics.LinearOptics.HongOuMandel`, source [`PhyslibQuantumOptics/LinearOptics/HongOuMandel.lean`](../../../PhyslibQuantumOptics/LinearOptics/HongOuMandel.lean).

## Model (assumptions, all explicit)

* **Two photons, first quantised.** A single photon lives in `ℂ² ⊗ ℂ^ι` (port `Fin 2`, internal
  mode `ι`, finite). Two identical bosons: a symmetric amplitude
  `Ψ : (Fin 2 × ι) → (Fin 2 × ι) → ℂ`, `Ψ a b = Ψ b a`.
* **One photon in each input port**, joint internal amplitude `Φ : ι → ι → ℂ`
  (`Φ x y`: port-`0` photon in mode `x`, port-`1` photon in mode `y`); `inputState Φ` is its
  symmetrisation. `Φ` may be entangled (a general pure biphoton).
* **Lossless, mode-independent beam splitter** `B` acting on both photons (`twoPhotonOut`).
* **Coincidence** = one photon in each output port, any internal modes (bucket detectors).

## Results

* `inputState_symm`, `coincProb_inputState` : the input is bosonic and always coincident.
* `coincProb_out` : `P_c = (T² + R²) ‖Φ‖² - 2 R T Re⟪Φ, SΦ⟫`, `S` the swap of the two photons.
* `coincProb_out_balanced` : 50:50 and `‖Φ‖ = 1` ⟹ `P_c = (1 - Re⟪Φ, SΦ⟫) / 2`.
* `swapInner_product` : `Φ = φ₀ ⊗ φ₁` ⟹ `⟪Φ, SΦ⟫ = |⟪φ₀, φ₁⟫|²`.
* `coincProb_product_balanced` : `P_c = (1 - |⟪φ₀, φ₁⟫|²) / 2`.
* `hom_visibility` : dip visibility `(P_dist - P_c) / P_dist = |⟪φ₀, φ₁⟫|² = |𝒪|²`,
  where `P_dist = 1/2` is the coincidence probability of orthogonal (distinguishable) photons.
* `coincProb_product`, `hom_visibility_general` : general `T, R`:
  `P_c = (T² + R²) - 2RT |⟪φ₀, φ₁⟫|²`, visibility `2RT/(T² + R²) · |⟪φ₀, φ₁⟫|²`.
* `swapInner_im` : `⟪Φ, SΦ⟫` is real.
* `totalProb_twoPhotonOut`, `coincProb_add_bunchProb_out` : the splitter conserves probability,
  `P_c + P_00 + P_11 = ‖Φ‖²`, so the dip moves coincidences into bunching.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.TwoPhoton`

Two-photon amplitude on (port, internal mode) pairs.

```lean
abbrev PhyslibQuantumOptics.TwoPhoton.{u_2} (ι : Type u_2) : Type u_2
```

Definition:

```lean
abbrev TwoPhoton (ι : Type*) := (Fin 2 × ι) → (Fin 2 × ι) → ℂ
```

### `PhyslibQuantumOptics.inputState`

One photon in each input port with joint internal amplitude `Φ`, symmetrised.

```lean
def PhyslibQuantumOptics.inputState.{u_1} {ι : Type u_1} (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.TwoPhoton ι
```

Definition:

```lean
noncomputable def inputState (Φ : ι → ι → ℂ) : TwoPhoton ι := fun a b =>
  (Real.sqrt 2 : ℂ)⁻¹ * ((if a.1 = 0 ∧ b.1 = 1 then Φ a.2 b.2 else 0) +
    (if a.1 = 1 ∧ b.1 = 0 then Φ b.2 a.2 else 0))
```

### `PhyslibQuantumOptics.twoPhotonOut`

The beam splitter acting on both photons (identity on internal modes).

```lean
def PhyslibQuantumOptics.twoPhotonOut.{u_1} {ι : Type u_1} (B : PhyslibQuantumOptics.BeamSplitter)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : PhyslibQuantumOptics.TwoPhoton ι
```

Definition:

```lean
def twoPhotonOut (B : BeamSplitter) (Ψ : TwoPhoton ι) : TwoPhoton ι := fun a b =>
  ∑ p₁, ∑ p₂, B.e a.1 p₁ * B.e b.1 p₂ * Ψ (p₁, a.2) (p₂, b.2)
```

### `PhyslibQuantumOptics.coincProb`

Probability of one photon in each port (internal modes summed).

```lean
def PhyslibQuantumOptics.coincProb.{u_1} {ι : Type u_1} [Fintype ι]
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : ℝ
```

Definition:

```lean
noncomputable def coincProb (Ψ : TwoPhoton ι) : ℝ :=
  ∑ x, ∑ y, (normSq (Ψ (0, x) (1, y)) + normSq (Ψ (1, x) (0, y)))
```

### `PhyslibQuantumOptics.normSqAmp`

`‖Φ‖² = ∑ |Φ x y|²`.

```lean
def PhyslibQuantumOptics.normSqAmp.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def normSqAmp (Φ : ι → ι → ℂ) : ℝ := ∑ x, ∑ y, normSq (Φ x y)
```

### `PhyslibQuantumOptics.swapInner`

Exchange overlap `⟪Φ, SΦ⟫ = ∑ conj (Φ x y) Φ y x`.

```lean
def PhyslibQuantumOptics.swapInner.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) : ℂ
```

Definition:

```lean
noncomputable def swapInner (Φ : ι → ι → ℂ) : ℂ := ∑ x, ∑ y, conj (Φ x y) * Φ y x
```

### `PhyslibQuantumOptics.inputState_symm`

```lean
theorem PhyslibQuantumOptics.inputState_symm.{u_1} {ι : Type u_1} (Φ : ι → ι → ℂ) (a b : Fin 2 × ι) :
  PhyslibQuantumOptics.inputState Φ a b = PhyslibQuantumOptics.inputState Φ b a
```

### `PhyslibQuantumOptics.coincProb_inputState`

Sanity check: the input has one photon in each port with probability `‖Φ‖²`.

```lean
theorem PhyslibQuantumOptics.coincProb_inputState.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb (PhyslibQuantumOptics.inputState Φ) =
    PhyslibQuantumOptics.normSqAmp Φ
```

### `PhyslibQuantumOptics.twoPhotonOut_inputState_01`

Output coincidence amplitude.

```lean
theorem PhyslibQuantumOptics.twoPhotonOut_inputState_01.{u_1} {ι : Type u_1}
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) (x y : ι) :
  PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ) (0, x) (1, y) =
    (↑√2)⁻¹ * (B.e 0 0 * B.e 1 1 * Φ x y + B.e 0 1 * B.e 1 0 * Φ y x)
```

### `PhyslibQuantumOptics.twoPhotonOut_inputState_10`

```lean
theorem PhyslibQuantumOptics.twoPhotonOut_inputState_10.{u_1} {ι : Type u_1}
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) (x y : ι) :
  PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ) (1, x) (0, y) =
    (↑√2)⁻¹ * (B.e 0 0 * B.e 1 1 * Φ y x + B.e 0 1 * B.e 1 0 * Φ x y)
```

### `PhyslibQuantumOptics.coincProb_out`

**HOM, general beam splitter.** `P_c = (T² + R²) ‖Φ‖² - 2 R T Re⟪Φ, SΦ⟫`.

```lean
theorem PhyslibQuantumOptics.coincProb_out.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ)) =
    (B.T ^ 2 + B.R ^ 2) * PhyslibQuantumOptics.normSqAmp Φ -
      2 * B.R * B.T * (PhyslibQuantumOptics.swapInner Φ).re
```

### `PhyslibQuantumOptics.coincProb_out_balanced`

```lean
theorem PhyslibQuantumOptics.coincProb_out_balanced.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ)
  (hΦ : PhyslibQuantumOptics.normSqAmp Φ = 1) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
        (PhyslibQuantumOptics.inputState Φ)) =
    (1 - (PhyslibQuantumOptics.swapInner Φ).re) / 2
```

Hypotheses:

- `hΦ : PhyslibQuantumOptics.normSqAmp Φ = 1`

### `PhyslibQuantumOptics.swapInner_product`

Product biphoton `Φ x y = φ₀ x φ₁ y`: `⟪Φ, SΦ⟫ = |⟪φ₀, φ₁⟫|²`.

```lean
theorem PhyslibQuantumOptics.swapInner_product.{u_1} {ι : Type u_1} [Fintype ι]
  (φ₀ φ₁ : EuclideanSpace ℂ ι) :
  (PhyslibQuantumOptics.swapInner fun x y => φ₀.ofLp x * φ₁.ofLp y) = ↑(‖inner ℂ φ₀ φ₁‖ ^ 2)
```

### `PhyslibQuantumOptics.normSqAmp_product`

```lean
theorem PhyslibQuantumOptics.normSqAmp_product.{u_1} {ι : Type u_1} [Fintype ι]
  (φ₀ φ₁ : EuclideanSpace ℂ ι) :
  (PhyslibQuantumOptics.normSqAmp fun x y => φ₀.ofLp x * φ₁.ofLp y) = ‖φ₀‖ ^ 2 * ‖φ₁‖ ^ 2
```

### `PhyslibQuantumOptics.coincProb_product_balanced`

**HOM dip.** Unit single-photon modes on a 50:50 splitter:
`P_c = (1 - |⟪φ₀, φ₁⟫|²) / 2`.

```lean
theorem PhyslibQuantumOptics.coincProb_product_balanced.{u_1} {ι : Type u_1} [Fintype ι]
  (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
        (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)) =
    (1 - ‖inner ℂ φ₀ φ₁‖ ^ 2) / 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.coincProb_orthogonal_balanced`

Distinguishable reference: orthogonal modes give `P_c = 1/2`.

```lean
theorem PhyslibQuantumOptics.coincProb_orthogonal_balanced.{u_1} {ι : Type u_1} [Fintype ι]
  (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) (h : inner ℂ φ₀ φ₁ = 0) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
        (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)) =
    1 / 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`
- `h : inner ℂ φ₀ φ₁ = 0`

### `PhyslibQuantumOptics.hom_visibility`

**HOM visibility** `(P_dist - P_c) / P_dist = |⟪φ₀, φ₁⟫|² = |𝒪|²`.

```lean
theorem PhyslibQuantumOptics.hom_visibility.{u_1} {ι : Type u_1} [Fintype ι] (φ₀ φ₁ : EuclideanSpace ℂ ι)
  (h₀ : ‖φ₀‖ = 1) (h₁ : ‖φ₁‖ = 1) :
  (1 / 2 -
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut PhyslibQuantumOptics.balanced
            (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y))) /
      (1 / 2) =
    ‖PhyslibQuantumOptics.overlap φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### General beam splitter, probability conservation, reality of the exchange term

### `PhyslibQuantumOptics.coincProb_product`

**HOM, product states, general beam splitter.**
`P_c = (T² + R²) - 2 R T |⟪φ₀, φ₁⟫|²`.

```lean
theorem PhyslibQuantumOptics.coincProb_product.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut B
        (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)) =
    B.T ^ 2 + B.R ^ 2 - 2 * B.R * B.T * ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.BeamSplitter.T_sq_add_R_sq_pos`

`T² + R² ≥ 1/2 > 0`, so the distinguishable-photon coincidence rate never vanishes.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.T_sq_add_R_sq_pos (B : PhyslibQuantumOptics.BeamSplitter) :
  0 < B.T ^ 2 + B.R ^ 2
```

### `PhyslibQuantumOptics.hom_visibility_general`

**HOM visibility, general beam splitter.** With `P_dist = T² + R²` the coincidence rate of
orthogonal (distinguishable) photons, `(P_dist - P_c) / P_dist = 2RT / (T² + R²) · |⟪φ₀, φ₁⟫|²`.
The prefactor is `≤ 1`, with equality iff `R = T`.

```lean
theorem PhyslibQuantumOptics.hom_visibility_general.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  (B.T ^ 2 + B.R ^ 2 -
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut B
            (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y))) /
      (B.T ^ 2 + B.R ^ 2) =
    2 * B.R * B.T / (B.T ^ 2 + B.R ^ 2) * ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.swapInner_im`

The exchange overlap is real: `⟪Φ, SΦ⟫` is the expectation of the Hermitian swap.

```lean
theorem PhyslibQuantumOptics.swapInner_im.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) :
  (PhyslibQuantumOptics.swapInner Φ).im = 0
```

### `PhyslibQuantumOptics.bunchProb`

Probability that both photons leave port `q` (internal modes summed).

```lean
def PhyslibQuantumOptics.bunchProb.{u_1} {ι : Type u_1} [Fintype ι] (q : Fin 2)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : ℝ
```

Definition:

```lean
noncomputable def bunchProb (q : Fin 2) (Ψ : TwoPhoton ι) : ℝ :=
  ∑ x, ∑ y, normSq (Ψ (q, x) (q, y))
```

### `PhyslibQuantumOptics.totalProb`

Total probability `∑_{a,b} |Ψ a b|²` of a two-photon amplitude.

```lean
def PhyslibQuantumOptics.totalProb.{u_1} {ι : Type u_1} [Fintype ι]
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : ℝ
```

Definition:

```lean
noncomputable def totalProb (Ψ : TwoPhoton ι) : ℝ := ∑ a, ∑ b, normSq (Ψ a b)
```

### `PhyslibQuantumOptics.totalProb_eq`

Every pair of photons is either coincident or bunched in one port.

```lean
theorem PhyslibQuantumOptics.totalProb_eq.{u_1} {ι : Type u_1} [Fintype ι]
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.totalProb Ψ =
    PhyslibQuantumOptics.coincProb Ψ + PhyslibQuantumOptics.bunchProb 0 Ψ +
      PhyslibQuantumOptics.bunchProb 1 Ψ
```

### `PhyslibQuantumOptics.totalProb_twoPhotonOut`

**Unitarity.** A lossless beam splitter conserves total two-photon probability.

```lean
theorem PhyslibQuantumOptics.totalProb_twoPhotonOut.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.totalProb (PhyslibQuantumOptics.twoPhotonOut B Ψ) =
    PhyslibQuantumOptics.totalProb Ψ
```

### `PhyslibQuantumOptics.coincProb_add_bunchProb_out`

**Probability conservation in HOM.** `P_c + P_00 + P_11 = ‖Φ‖²`: what the dip removes
from coincidences reappears as bunching.

```lean
theorem PhyslibQuantumOptics.coincProb_add_bunchProb_out.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ)) +
        PhyslibQuantumOptics.bunchProb 0
          (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ)) +
      PhyslibQuantumOptics.bunchProb 1
        (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ)) =
    PhyslibQuantumOptics.normSqAmp Φ
```
