# Mixed-state inputs to Hong–Ou–Mandel and Zou–Wang–Mandel

Module `PhyslibQuantumOptics.LinearOptics.MixedInputs`, source [`PhyslibQuantumOptics/LinearOptics/MixedInputs.lean`](../../../PhyslibQuantumOptics/LinearOptics/MixedInputs.lean).

## Model (assumptions, all explicit)

* **Mixed biphoton (HOM).** The joint internal state of the two photons (port-`0` photon first) is
  a density matrix `ρ` on `ι × ι`. A mixed state is realised by an ensemble of pure biphotons
  `Φ_k` with weights `w_k`; its density matrix is `ensembleDensity w Φ`, and the coincidence
  probability is the ensemble average of `coincProb_out`. `ensemble_coincProb` shows the average
  depends on the ensemble only through `ρ`, which justifies `mixedCoincProb B ρ` as *the*
  coincidence probability of `ρ`.
* **Independent photons.** Photon `0` in state `ρ₀`, photon `1` in `ρ₁` (Physlib `MState`s): the
  joint state is `ρ₀ ⊗ ρ₁` (Kronecker product).
* **Heralded photons.** A pure signal–idler state `ψ` whose idler is detected by a bucket detector
  (any mode, unit efficiency) leaves the signal in the reduced state `Tr_idler |ψ⟩⟨ψ|`.
* **ZWM ensemble.** The pair states `(φ₀, φ₁)` of the two crystals are drawn from an ensemble
  `(w_k, φ₀ k, φ₁ k)` (e.g. pump or path-length fluctuations), with common emission amplitudes.

## Results

* `trace_ensembleDensity`, `swapTrace_ensembleDensity` : `Tr ρ = ∑ w_k ‖Φ_k‖²`,
  `Tr(ρ S) = ∑ w_k ⟪Φ_k, SΦ_k⟫`.
* `ensemble_coincProb` : `∑ w_k P_c(Φ_k) = (T² + R²) Re Tr ρ - 2RT Re Tr(ρ S)`.
* `swapTrace_kronecker` : `Tr((ρ₀ ⊗ ρ₁) S) = Tr(ρ₀ ρ₁)`.
* `mixedCoincProb_product`, `mixedCoincProb_product_balanced` : independent photons,
  `P_c = (T² + R²) - 2RT Re Tr(ρ₀ρ₁)`; 50:50 ⟹ `(1 - Re Tr(ρ₀ρ₁))/2`.
* `hom_visibility_mixed` : visibility `Re Tr(ρ₀ ρ₁)`; `hom_visibility_identical` : identical
  photons, visibility = purity `Tr ρ²`.
* `hom_visibility_heralded` : two independent identical heralded sources: visibility `= 1 / K`,
  `K` the effective Schmidt number (`SchmidtNumber.lean`) of the pair state.
* `detProb_ensemble`, `visibility_ensemble` : the averaged ZWM fringe is again `A + Re(e^{iθ} z)`
  with `A = ∑ w_k A_k`, `z = ∑ w_k z_k`; visibility `|∑ w_k z_k| / ∑ w_k A_k`.
* `visibility_ensemble_balanced`, `visibility_ensemble_le` : 50:50, `|α| = |β|`, unit states:
  `V = |∑ w_k ⟪φ₀ k, φ₁ k⟫| ≤ ∑ w_k |⟪φ₀ k, φ₁ k⟫|`: averaging never raises the visibility.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.ensembleDensity`

Density matrix of an ensemble of biphotons: `ρ = ∑ w_k |Φ_k⟩⟨Φ_k|`.

```lean
def PhyslibQuantumOptics.ensembleDensity.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype κ]
  (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) : Matrix (ι × ι) (ι × ι) ℂ
```

Definition:

```lean
def ensembleDensity {κ : Type*} [Fintype κ] (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => ∑ k, (w k : ℂ) * (Φ k a.1 a.2 * conj (Φ k b.1 b.2))
```

### `PhyslibQuantumOptics.swapTrace`

Exchange trace `Tr(ρ S) = ∑_{x,y} ρ (y, x) (x, y)`, `S` the swap of the two photons.

```lean
def PhyslibQuantumOptics.swapTrace.{u_1} {ι : Type u_1} [Fintype ι] (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℂ
```

Definition:

```lean
def swapTrace (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℂ := ∑ x, ∑ y, ρ (y, x) (x, y)
```

### `PhyslibQuantumOptics.trace_ensembleDensity`

```lean
theorem PhyslibQuantumOptics.trace_ensembleDensity.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
  (PhyslibQuantumOptics.ensembleDensity w Φ).trace =
    ∑ k, ↑(w k * PhyslibQuantumOptics.normSqAmp (Φ k))
```

### `PhyslibQuantumOptics.swapTrace_ensembleDensity`

```lean
theorem PhyslibQuantumOptics.swapTrace_ensembleDensity.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
  PhyslibQuantumOptics.swapTrace (PhyslibQuantumOptics.ensembleDensity w Φ) =
    ∑ k, ↑(w k) * PhyslibQuantumOptics.swapInner (Φ k)
```

### `PhyslibQuantumOptics.mixedCoincProb`

Coincidence probability of a mixed biphoton `ρ` (justified by `ensemble_coincProb`).

```lean
def PhyslibQuantumOptics.mixedCoincProb.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ
```

Definition:

```lean
noncomputable def mixedCoincProb (B : BeamSplitter) (ρ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ :=
  (B.T ^ 2 + B.R ^ 2) * ρ.trace.re - 2 * B.R * B.T * (swapTrace ρ).re
```

### `PhyslibQuantumOptics.ensemble_coincProb`

**Mixed HOM.** The ensemble average of the coincidence probability depends only on the
density matrix: `∑ w_k P_c(Φ_k) = (T² + R²) Re Tr ρ - 2RT Re Tr(ρ S)`.

```lean
theorem PhyslibQuantumOptics.ensemble_coincProb.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] (B : PhyslibQuantumOptics.BeamSplitter) (w : κ → ℝ) (Φ : κ → ι → ι → ℂ) :
  ∑ k,
      w k *
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState (Φ k))) =
    PhyslibQuantumOptics.mixedCoincProb B (PhyslibQuantumOptics.ensembleDensity w Φ)
```

### `PhyslibQuantumOptics.ensemble_coincProb_eq`

Two ensembles with the same density matrix give the same coincidence rate.

```lean
theorem PhyslibQuantumOptics.ensemble_coincProb_eq.{u_1, u_2, u_3} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] (B : PhyslibQuantumOptics.BeamSplitter) {κ' : Type u_3} [Fintype κ'] (w : κ → ℝ)
  (Φ : κ → ι → ι → ℂ) (w' : κ' → ℝ) (Φ' : κ' → ι → ι → ℂ)
  (h : PhyslibQuantumOptics.ensembleDensity w Φ = PhyslibQuantumOptics.ensembleDensity w' Φ') :
  ∑ k,
      w k *
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState (Φ k))) =
    ∑ k,
      w' k *
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState (Φ' k)))
```

Hypotheses:

- `h : PhyslibQuantumOptics.ensembleDensity w Φ = PhyslibQuantumOptics.ensembleDensity w' Φ'`

### `PhyslibQuantumOptics.swapTrace_kronecker`

`Tr((ρ₀ ⊗ ρ₁) S) = Tr(ρ₀ ρ₁)`.

```lean
theorem PhyslibQuantumOptics.swapTrace_kronecker.{u_1} {ι : Type u_1} [Fintype ι] (ρ₀ ρ₁ : Matrix ι ι ℂ) :
  PhyslibQuantumOptics.swapTrace (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) ρ₀ ρ₁) =
    (ρ₀ * ρ₁).trace
```

### `PhyslibQuantumOptics.mixedCoincProb_product`

**HOM with independent mixed photons**: `P_c = (T² + R²) - 2RT Re Tr(ρ₀ ρ₁)`.

```lean
theorem PhyslibQuantumOptics.mixedCoincProb_product.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (ρ₀ ρ₁ : MState ι) :
  PhyslibQuantumOptics.mixedCoincProb B (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) ρ₀.m ρ₁.m) =
    B.T ^ 2 + B.R ^ 2 - 2 * B.R * B.T * (ρ₀.m * ρ₁.m).trace.re
```

### `PhyslibQuantumOptics.mixedCoincProb_product_balanced`

```lean
theorem PhyslibQuantumOptics.mixedCoincProb_product_balanced.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (ρ₀ ρ₁ : MState ι) :
  PhyslibQuantumOptics.mixedCoincProb PhyslibQuantumOptics.balanced
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) ρ₀.m ρ₁.m) =
    (1 - (ρ₀.m * ρ₁.m).trace.re) / 2
```

### `PhyslibQuantumOptics.hom_visibility_mixed`

**HOM visibility for mixed photons** `= Re Tr(ρ₀ ρ₁)` (50:50, relative to `P_dist = 1/2`).

```lean
theorem PhyslibQuantumOptics.hom_visibility_mixed.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (ρ₀ ρ₁ : MState ι) :
  (1 / 2 -
        PhyslibQuantumOptics.mixedCoincProb PhyslibQuantumOptics.balanced
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) ρ₀.m ρ₁.m)) /
      (1 / 2) =
    (ρ₀.m * ρ₁.m).trace.re
```

### `PhyslibQuantumOptics.hom_visibility_identical`

**Identical mixed photons**: the HOM visibility is the purity `Tr ρ²`.

```lean
theorem PhyslibQuantumOptics.hom_visibility_identical.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (ρ : MState ι) :
  (1 / 2 -
        PhyslibQuantumOptics.mixedCoincProb PhyslibQuantumOptics.balanced
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) ρ.m ρ.m)) /
      (1 / 2) =
    ↑ρ.purity
```

### `PhyslibQuantumOptics.hom_visibility_heralded`

**Heralded photons.** Two independent sources, each emitting the pure pair state `ψ`
(signal `d₁`, idler `d₂`), heralded by bucket detection of the idler: the HOM visibility between
the two heralded signal photons is `1 / K`, `K` the effective Schmidt number of `ψ`. Spectrally
pure heralded photons (`V = 1`) need a separable pair state (`effectiveSchmidtNumber_eq_one_iff`).

```lean
theorem PhyslibQuantumOptics.hom_visibility_heralded.{u_3, u_4} {d₁ : Type u_3} {d₂ : Type u_4} [Fintype d₁]
  [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] (ψ : Ket (d₁ × d₂)) :
  (1 / 2 -
        PhyslibQuantumOptics.mixedCoincProb PhyslibQuantumOptics.balanced
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (MState.pure ψ).traceRight.m
            (MState.pure ψ).traceRight.m)) /
      (1 / 2) =
    1 / PhyslibQuantumOptics.effectiveSchmidtNumber ψ
```

### `PhyslibQuantumOptics.fringeVisibility_offset_add_re`

A fringe `A + Re(e^{iθ} z)` has visibility `|z| / A`.

```lean
theorem PhyslibQuantumOptics.fringeVisibility_offset_add_re (A : ℝ) (z : ℂ) :
  (PhyslibQuantumOptics.fringeVisibility fun θ => A + (Complex.exp (↑θ * Complex.I) * z).re) =
    ‖z‖ / A
```

### `PhyslibQuantumOptics.detProb_ensemble`

The ensemble-averaged fringe is `∑ w_k A_k + Re(e^{iθ} ∑ w_k z_k)`.

```lean
theorem PhyslibQuantumOptics.detProb_ensemble.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {κ : Type u_2} [Fintype κ] (B : PhyslibQuantumOptics.BeamSplitter)
  (α β : ℂ) (w : κ → ℝ) (φ₀ φ₁ : κ → H) (θ : ℝ) :
  ∑ k, w k * B.detProb (PhyslibQuantumOptics.zwmState α β (φ₀ k) (φ₁ k) θ) 0 =
    ∑ k, w k * PhyslibQuantumOptics.zwmOffset B α β (φ₀ k) (φ₁ k) +
      (Complex.exp (↑θ * Complex.I) *
          ∑ k, ↑(w k) * PhyslibQuantumOptics.zwmAmp B α β (φ₀ k) (φ₁ k)).re
```

### `PhyslibQuantumOptics.visibility_ensemble`

**Visibility of an averaged ZWM fringe**: `V = |∑ w_k z_k| / ∑ w_k A_k`.

```lean
theorem PhyslibQuantumOptics.visibility_ensemble.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {κ : Type u_2} [Fintype κ] (B : PhyslibQuantumOptics.BeamSplitter)
  (α β : ℂ) (w : κ → ℝ) (φ₀ φ₁ : κ → H) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      ∑ k, w k * B.detProb (PhyslibQuantumOptics.zwmState α β (φ₀ k) (φ₁ k) θ) 0) =
    ‖∑ k, ↑(w k) * PhyslibQuantumOptics.zwmAmp B α β (φ₀ k) (φ₁ k)‖ /
      ∑ k, w k * PhyslibQuantumOptics.zwmOffset B α β (φ₀ k) (φ₁ k)
```

### `PhyslibQuantumOptics.visibility_ensemble_balanced`

**Averaged ZWM, 50:50, equal amplitudes, unit states:** `V = |∑ w_k ⟪φ₀ k, φ₁ k⟫|`.

```lean
theorem PhyslibQuantumOptics.visibility_ensemble_balanced.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {κ : Type u_2} [Fintype κ] (α β : ℂ) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0)
  (w : κ → ℝ) (hw1 : ∑ k, w k = 1) (φ₀ φ₁ : κ → H) (h₀ : ∀ (k : κ), ‖φ₀ k‖ = 1)
  (h₁ : ∀ (k : κ), ‖φ₁ k‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      ∑ k,
        w k *
          PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β (φ₀ k) (φ₁ k) θ)
            0) =
    ‖∑ k, ↑(w k) * inner ℂ (φ₀ k) (φ₁ k)‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `hw1 : ∑ k, w k = 1`
- `h₀ : ∀ (k : κ), ‖φ₀ k‖ = 1`
- `h₁ : ∀ (k : κ), ‖φ₁ k‖ = 1`

### `PhyslibQuantumOptics.visibility_ensemble_le`

**Averaging never raises the visibility**: `|∑ w_k ⟪φ₀ k, φ₁ k⟫| ≤ ∑ w_k |⟪φ₀ k, φ₁ k⟫|`.

```lean
theorem PhyslibQuantumOptics.visibility_ensemble_le.{u_1, u_2} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {κ : Type u_2} [Fintype κ] (α β : ℂ) (hαβ : ‖α‖ = ‖β‖) (hα : α ≠ 0)
  (w : κ → ℝ) (hw : ∀ (k : κ), 0 ≤ w k) (hw1 : ∑ k, w k = 1) (φ₀ φ₁ : κ → H)
  (h₀ : ∀ (k : κ), ‖φ₀ k‖ = 1) (h₁ : ∀ (k : κ), ‖φ₁ k‖ = 1) :
  (PhyslibQuantumOptics.fringeVisibility fun θ =>
      ∑ k,
        w k *
          PhyslibQuantumOptics.balanced.detProb (PhyslibQuantumOptics.zwmState α β (φ₀ k) (φ₁ k) θ)
            0) ≤
    ∑ k, w k * ‖inner ℂ (φ₀ k) (φ₁ k)‖
```

Hypotheses:

- `hαβ : ‖α‖ = ‖β‖`
- `hα : α ≠ 0`
- `hw : ∀ (k : κ), 0 ≤ w k`
- `hw1 : ∑ k, w k = 1`
- `h₀ : ∀ (k : κ), ‖φ₀ k‖ = 1`
- `h₁ : ∀ (k : κ), ‖φ₁ k‖ = 1`
