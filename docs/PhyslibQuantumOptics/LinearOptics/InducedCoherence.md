# Zou–Wang–Mandel induced coherence: visibility = |𝒪|

Module `PhyslibQuantumOptics.LinearOptics.InducedCoherence`, source [`PhyslibQuantumOptics/LinearOptics/InducedCoherence.lean`](../../../PhyslibQuantumOptics/LinearOptics/InducedCoherence.lean).

## Model (assumptions, all explicit)

* **Low gain, one pair.** The two crystals emit one signal–idler pair in total, coherently:
  crystal `k` with amplitude `α`, resp. `e^{iθ} β`. The state is
  `|Ψ(θ)⟩ = α |path 0⟩ ⊗ φ₀ + e^{iθ} β |path 1⟩ ⊗ φ₁`, with `φₖ ∈ H` the full internal state of
  pair `k` (signal internal modes ⊗ idler, including any loss modes). `θ` is the scanned phase.
* **Lossless, mode-independent beam splitter** `B` on the signal path label (`BeamSplitter.lean`).
* **Bucket detector** in output port `0`: it registers the signal in any internal mode and the
  idler is not detected, so the count rate is `‖⟨0| B |Ψ⟩‖²` (partial trace over `H`).

## Results

* `detProb_eq` : `P(θ) = A + Re(e^{iθ} z)` with
  `A = |B₀₀|²|α|²‖φ₀‖² + |B₀₁|²|β|²‖φ₁‖²`, `z = 2 conj(B₀₀ α) B₀₁ β ⟪φ₀, φ₁⟫`.
* `isGreatest_detProb`, `isLeast_detProb` : the fringe extremes are `A ± |z|`.
* `visibility_eq` : `V = |z| / A`.
* `visibility_balanced` : 50:50 splitter, `|α| = |β|`, unit `φₖ` ⟹ `V = |⟪φ₀, φ₁⟫| = |𝒪|`.
* `inner_of_transmission` / `visibility_balanced_transmission` : if crystal 1's idler crosses an
  object of amplitude transmission `τ` before crystal 2 (`φ₀ = τ χ + λ`, `λ ⟂ φ₁`), then
  `V = |τ| |⟪χ, φ₁⟫|`.
  `norm_transmission_le_one` / `visibility_balanced_transmission_le` : with `χ` unit and `λ ⟂ χ`,
  `|τ| ≤ 1`, so an object can only lower `V`.
* `inner_tmul_tmul` : for product states `φₖ = sₖ ⊗ iₖ`, `⟪φ₀, φ₁⟫ = ⟪s₀, s₁⟫ ⟪i₀, i₁⟫`.
* `visibility_balanced_product` : identical unit signals, unit idlers ⟹ `V = |⟪i₀, i₁⟫|`.

Only output port `0` is treated; port `1` is the same computation with the second row of `B`.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.BeamSplitter.output`

Output amplitude in port `q` of a single photon with path amplitudes `ψ`.

```lean
def PhyslibQuantumOptics.BeamSplitter.output.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : H
```

Definition:

```lean
def BeamSplitter.output (B : BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : H :=
  ∑ p, B.e q p • ψ p
```

### `PhyslibQuantumOptics.BeamSplitter.detProb`

Bucket-detector probability in port `q` (internal modes, incl. the idler, traced out).

```lean
def PhyslibQuantumOptics.BeamSplitter.detProb.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def BeamSplitter.detProb (B : BeamSplitter) (ψ : Fin 2 → H) (q : Fin 2) : ℝ :=
  ‖B.output ψ q‖ ^ 2
```

### `PhyslibQuantumOptics.zwmState`

Two-crystal state: path `0` carries `α φ₀`, path `1` carries `e^{iθ} β φ₁`.

```lean
def PhyslibQuantumOptics.zwmState.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) : Fin 2 → H
```

Definition:

```lean
noncomputable def zwmState (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) : Fin 2 → H :=
  ![α • φ₀, (exp (θ * I) * β) • φ₁]
```

### `PhyslibQuantumOptics.zwmOffset`

Fringe offset `A`.

```lean
def PhyslibQuantumOptics.zwmOffset.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℝ
```

Definition:

```lean
noncomputable def zwmOffset (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℝ :=
  normSq (B.e 0 0) * normSq α * ‖φ₀‖ ^ 2 + normSq (B.e 0 1) * normSq β * ‖φ₁‖ ^ 2
```

### `PhyslibQuantumOptics.zwmAmp`

Complex fringe amplitude `z`.

```lean
def PhyslibQuantumOptics.zwmAmp.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℂ
```

Definition:

```lean
noncomputable def zwmAmp (B : BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) : ℂ :=
  2 * (conj (B.e 0 0 * α) * (B.e 0 1 * β) * ⟪φ₀, φ₁⟫)
```

### `PhyslibQuantumOptics.detProb_eq`

**Fringe.** `P(θ) = A + Re(e^{iθ} z)`.

```lean
theorem PhyslibQuantumOptics.detProb_eq.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) (θ : ℝ) :
  B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0 =
    PhyslibQuantumOptics.zwmOffset B α β φ₀ φ₁ +
      (Complex.exp (↑θ * Complex.I) * PhyslibQuantumOptics.zwmAmp B α β φ₀ φ₁).re
```

### `PhyslibQuantumOptics.isGreatest_re_exp_mul`

`Re(e^{iθ} z)` ranges exactly over `[-|z|, |z|]`.

```lean
theorem PhyslibQuantumOptics.isGreatest_re_exp_mul (z : ℂ) :
  IsGreatest (Set.range fun θ => (Complex.exp (↑θ * Complex.I) * z).re) ‖z‖
```

### `PhyslibQuantumOptics.isLeast_re_exp_mul`

```lean
theorem PhyslibQuantumOptics.isLeast_re_exp_mul (z : ℂ) :
  IsLeast (Set.range fun θ => (Complex.exp (↑θ * Complex.I) * z).re) (-‖z‖)
```

### `PhyslibQuantumOptics.isGreatest_detProb`

Fringe maximum `A + |z|`.

```lean
theorem PhyslibQuantumOptics.isGreatest_detProb.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) :
  IsGreatest (Set.range fun θ => B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0)
    (PhyslibQuantumOptics.zwmOffset B α β φ₀ φ₁ + ‖PhyslibQuantumOptics.zwmAmp B α β φ₀ φ₁‖)
```

### `PhyslibQuantumOptics.isLeast_detProb`

Fringe minimum `A - |z|`.

```lean
theorem PhyslibQuantumOptics.isLeast_detProb.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) :
  IsLeast (Set.range fun θ => B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0)
    (PhyslibQuantumOptics.zwmOffset B α β φ₀ φ₁ - ‖PhyslibQuantumOptics.zwmAmp B α β φ₀ φ₁‖)
```

### `PhyslibQuantumOptics.fringeVisibility`

Fringe visibility `(P_max - P_min) / (P_max + P_min)` of a phase scan.

```lean
def PhyslibQuantumOptics.fringeVisibility (P : ℝ → ℝ) : ℝ
```

Definition:

```lean
noncomputable def fringeVisibility (P : ℝ → ℝ) : ℝ :=
  (sSup (Set.range P) - sInf (Set.range P)) / (sSup (Set.range P) + sInf (Set.range P))
```

### `PhyslibQuantumOptics.visibility_eq`

**Visibility** `V = |z| / A`.

If `A = 0` (no light reaches port `0`) then `|z| ≤ A` forces `z = 0`, and both sides are `0`
only by Lean's convention `x / 0 = 0`; the physical statement assumes `A > 0`, which holds e.g.
under the hypotheses of `visibility_balanced` (there `A = |α|²`).

```lean
theorem PhyslibQuantumOptics.visibility_eq.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (B : PhyslibQuantumOptics.BeamSplitter) (α β : ℂ) (φ₀ φ₁ : H) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      B.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0) =
    ‖PhyslibQuantumOptics.zwmAmp B α β φ₀ φ₁‖ / PhyslibQuantumOptics.zwmOffset B α β φ₀ φ₁
```

### `PhyslibQuantumOptics.visibility_balanced`

**Zou–Wang–Mandel.** 50:50 splitter, equal pair amplitudes, normalised pair states:
the signal fringe visibility is `|⟪φ₀, φ₁⟫| = |𝒪|`.

```lean
theorem PhyslibQuantumOptics.visibility_balanced.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0) =
    ‖inner ℂ φ₀ φ₁‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.visibility_balanced_overlap`

Same, stated with the normalised overlap `𝒪` of `Overlap.lean`.

```lean
theorem PhyslibQuantumOptics.visibility_balanced_overlap.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (α β : ℂ) (φ₀ φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β φ₀ φ₁ θ) 0) =
    ‖PhyslibQuantumOptics.overlap φ₀ φ₁‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.inner_of_transmission`

Idler transmission `τ` between the crystals: if `φ₀ = τ χ + λ` with the loss part `λ`
orthogonal to `φ₁`, then `⟪φ₀, φ₁⟫ = conj τ ⟪χ, φ₁⟫`.

```lean
theorem PhyslibQuantumOptics.inner_of_transmission.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (φ₁ : H) (τ : ℂ) (χ l : H) (hl : inner ℂ l φ₁ = 0) :
  inner ℂ (τ • χ + l) φ₁ = (starRingEnd ℂ) τ * inner ℂ χ φ₁
```

Hypotheses:

- `hl : inner ℂ l φ₁ = 0`

### `PhyslibQuantumOptics.visibility_balanced_transmission`

**ZWM with an object.** `V = |τ| |⟪χ, φ₁⟫|`.

As stated this is algebra: `χ` and `l` are only constrained by `‖τ χ + l‖ = 1` and `l ⟂ φ₁`.
For `τ` to be the object's amplitude transmission, take `χ` a unit vector and `l ⟂ χ` (the
reflected/absorbed part); then `|τ| ≤ 1` (`norm_transmission_le_one`) and
`V ≤ |⟪χ, φ₁⟫|` (`visibility_balanced_transmission_le`).

```lean
theorem PhyslibQuantumOptics.visibility_balanced_transmission.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (α β : ℂ) (φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (τ : ℂ) (χ l : H)
  (hl : inner ℂ l φ₁ = 0) (h₀ : ‖τ • χ + l‖ = 1) (h₁ : ‖φ₁‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β (τ • χ + l) φ₁ θ)
        0) =
    ‖τ‖ * ‖inner ℂ χ φ₁‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `hl : inner ℂ l φ₁ = 0`
- `h₀ : ‖τ • χ + l‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.norm_transmission_le_one`

With `χ` a unit vector and the loss part `l ⟂ χ`, normalisation of `τ χ + l` forces
`|τ|² + ‖l‖² = 1`, so `|τ| ≤ 1`: `τ` is a genuine amplitude transmission.

```lean
theorem PhyslibQuantumOptics.norm_transmission_le_one.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (τ : ℂ) (χ l : H) (hχ : ‖χ‖ = 1) (hχl : inner ℂ χ l = 0)
  (h₀ : ‖τ • χ + l‖ = 1) : ‖τ‖ ≤ 1
```

Hypotheses:

- `hχ : ‖χ‖ = 1`
- `hχl : inner ℂ χ l = 0`
- `h₀ : ‖τ • χ + l‖ = 1`

### `PhyslibQuantumOptics.visibility_balanced_transmission_le`

**An object can only lower the ZWM visibility**: `V = |τ| |⟪χ, φ₁⟫| ≤ |⟪χ, φ₁⟫|`, with
equality iff `|τ| = 1` or `⟪χ, φ₁⟫ = 0`.

```lean
theorem PhyslibQuantumOptics.visibility_balanced_transmission_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (α β : ℂ) (φ₁ : H) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (τ : ℂ) (χ l : H)
  (hχ : ‖χ‖ = 1) (hχl : inner ℂ χ l = 0) (hl : inner ℂ l φ₁ = 0) (h₀ : ‖τ • χ + l‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β (τ • χ + l) φ₁ θ)
        0) ≤
    ‖inner ℂ χ φ₁‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `hχ : ‖χ‖ = 1`
- `hχl : inner ℂ χ l = 0`
- `hl : inner ℂ l φ₁ = 0`
- `h₀ : ‖τ • χ + l‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.inner_tmul_tmul`

Product pair states: the overlap factorises into signal and idler overlaps.

```lean
theorem PhyslibQuantumOptics.inner_tmul_tmul.{u_2, u_3} {S : Type u_2} {I : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [NormedAddCommGroup I] [InnerProductSpace ℂ I] (s₀ s₁ : S) (i₀ i₁ : I) :
  inner ℂ (s₀ ⊗ₜ[ℂ] i₀) (s₁ ⊗ₜ[ℂ] i₁) = inner ℂ s₀ s₁ * inner ℂ i₀ i₁
```

### `PhyslibQuantumOptics.visibility_balanced_product`

**ZWM for product pair states.** If both crystals emit the same unit signal state `s` and
idler states `i₀`, `i₁` (`φₖ = s ⊗ iₖ`), the signal fringe visibility is the idler overlap
`|⟪i₀, i₁⟫|`: the signal fringes measure the idler distinguishability.

```lean
theorem PhyslibQuantumOptics.visibility_balanced_product.{u_2, u_3} (α β : ℂ) {S : Type u_2} {I : Type u_3}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
  (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0) (s : S) (i₀ i₁ : I) (hs : ‖s‖ = 1) (h₀ : ‖i₀‖ = 1)
  (h₁ : ‖i₁‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      PhyslibQuantumOptics.balanced.detProb
        (PhyslibQuantumOptics.zwmState α β (s ⊗ₜ[ℂ] i₀) (s ⊗ₜ[ℂ] i₁) θ) 0) =
    ‖inner ℂ i₀ i₁‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `hs : ‖s‖ = 1`
- `h₀ : ‖i₀‖ = 1`
- `h₁ : ‖i₁‖ = 1`
