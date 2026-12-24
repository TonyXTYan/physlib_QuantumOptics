# Dispersive beam splitters and Hong–Ou–Mandel

Module `PhyslibQuantumOptics.LinearOptics.DispersiveBeamSplitter`, source [`PhyslibQuantumOptics/LinearOptics/DispersiveBeamSplitter.lean`](../../../PhyslibQuantumOptics/LinearOptics/DispersiveBeamSplitter.lean).

## Model (assumptions, all explicit)

* A **dispersive lossless beam splitter** is a family `B x` of lossless beam splitters, one per
  internal mode `x` (frequency bin, say): splitting ratio and phases may depend on `x`. It does not
  mix internal modes. Port matrix `M x = (B x).U`, acted on both photons by `twoPhotonOutGen`.
* Two photons, one per input port, joint amplitude `Φ`, bucket coincidences (`HongOuMandel.lean`).

## Results

* `coincProb_dispersive` : with `T_x, R_x` the splitting ratios and
  `u_x = conj(B_x₀₀) B_x₀₁` (`|u_x|² = T_x R_x`),
  `P_c = ∑_{x,y} (T_x T_y |Φ x y|² + R_x R_y |Φ y x|²) - 2 Re⟪Φ̃, SΦ̃⟫`, `Φ̃ x y = conj(u_x) Φ x y`.
  Dispersion enters only through `u_x`: in the exchange term it acts like a spectral filter and
  phase on the port-`0` photon.
* `coincProb_dispersive_nondispersive` : a constant family recovers `coincProb_out`.
* `coincProb_out_symmetric` : indistinguishable photons (`Φ y x = Φ x y`) through a lossless
  splitter: `P_c = (T - R)² ‖Φ‖²` (zero iff 50:50).
* `coincProb_dispersive_ge` : with a mode-independent splitting ratio `T`, any dispersion gives
  `P_c ≥ (T - R)² ‖Φ‖²`: it can only fill the HOM dip, never deepen it.
* `twoPhotonOutGen_inputPhases`, `coincProb_outputPhases` : phases on the *input* ports are a
  change of the biphoton, `Φ x y ↦ ph₀(x) ph₁(y) Φ x y`; phases on the *output* ports drop out of
  coincidences. These hold for any (also lossy) mode-dependent two-port.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.BeamSplitter.crossAmp`

`u = conj(B₀₀) B₀₁`; its phase is the reflection–transmission phase difference.

```lean
def PhyslibQuantumOptics.BeamSplitter.crossAmp (B : PhyslibQuantumOptics.BeamSplitter) : ℂ
```

Definition:

```lean
def BeamSplitter.crossAmp (B : BeamSplitter) : ℂ := conj (B.e 0 0) * B.e 0 1
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_crossAmp`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_crossAmp (B : PhyslibQuantumOptics.BeamSplitter) :
  Complex.normSq B.crossAmp = B.T * B.R
```

### `PhyslibQuantumOptics.BeamSplitter.conj_e11_mul_e10`

From orthogonality of the columns: `conj(B₁₁) B₁₀ = -conj u`.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.conj_e11_mul_e10 (B : PhyslibQuantumOptics.BeamSplitter) :
  (starRingEnd ℂ) (B.e 1 1) * B.e 1 0 = -(starRingEnd ℂ) B.crossAmp
```

### `PhyslibQuantumOptics.dispMatrix`

Port matrices of a dispersive lossless splitter.

```lean
def PhyslibQuantumOptics.dispMatrix.{u_1} {ι : Type u_1} (B : ι → PhyslibQuantumOptics.BeamSplitter) :
  ι → Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def dispMatrix (B : ι → BeamSplitter) : ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun x => ((B x).U : Matrix (Fin 2) (Fin 2) ℂ)
```

### `PhyslibQuantumOptics.coincProb_dispersive`

**HOM through a dispersive lossless splitter.**

```lean
theorem PhyslibQuantumOptics.coincProb_dispersive.{u_1} {ι : Type u_1} [Fintype ι]
  (B : ι → PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (PhyslibQuantumOptics.dispMatrix B)
        (PhyslibQuantumOptics.inputState Φ)) =
    ∑ x,
        ∑ y,
          ((B x).T * (B y).T * Complex.normSq (Φ x y) +
            (B x).R * (B y).R * Complex.normSq (Φ y x)) -
      2 * (PhyslibQuantumOptics.swapInner fun x y => (starRingEnd ℂ) (B x).crossAmp * Φ x y).re
```

### `PhyslibQuantumOptics.coincProb_dispersive_nondispersive`

A constant family is the ordinary (non-dispersive) beam splitter of `HongOuMandel.lean`.

```lean
theorem PhyslibQuantumOptics.coincProb_dispersive_nondispersive.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (PhyslibQuantumOptics.dispMatrix fun x => B)
        (PhyslibQuantumOptics.inputState Φ)) =
    PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ))
```

### `PhyslibQuantumOptics.swapInner_symmetric`

```lean
theorem PhyslibQuantumOptics.swapInner_symmetric.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ)
  (hΦ : ∀ (x y : ι), Φ y x = Φ x y) :
  PhyslibQuantumOptics.swapInner Φ = ↑(PhyslibQuantumOptics.normSqAmp Φ)
```

Hypotheses:

- `hΦ : ∀ (x y : ι), Φ y x = Φ x y`

### `PhyslibQuantumOptics.coincProb_out_symmetric`

**Perfectly indistinguishable photons** through a lossless splitter:
`P_c = (T - R)² ‖Φ‖²`, zero iff `T = R`.

```lean
theorem PhyslibQuantumOptics.coincProb_out_symmetric.{u_1} {ι : Type u_1} [Fintype ι]
  (B : PhyslibQuantumOptics.BeamSplitter) (Φ : ι → ι → ℂ) (hΦ : ∀ (x y : ι), Φ y x = Φ x y) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOut B (PhyslibQuantumOptics.inputState Φ)) =
    (B.T - B.R) ^ 2 * PhyslibQuantumOptics.normSqAmp Φ
```

Hypotheses:

- `hΦ : ∀ (x y : ι), Φ y x = Φ x y`

### `PhyslibQuantumOptics.coincProb_dispersive_ge`

**Dispersion only fills the dip.** If the splitting ratio is the same for every internal mode
(`T_x = T`), then for any reflection/transmission phases and any input,
`P_c ≥ (T - R)² ‖Φ‖²`, the coincidence rate of perfectly indistinguishable photons through the
non-dispersive splitter (`coincProb_out_symmetric`).

```lean
theorem PhyslibQuantumOptics.coincProb_dispersive_ge.{u_1} {ι : Type u_1} [Fintype ι]
  (B : ι → PhyslibQuantumOptics.BeamSplitter) (T : ℝ) (hT : ∀ (x : ι), (B x).T = T)
  (Φ : ι → ι → ℂ) :
  (T - (1 - T)) ^ 2 * PhyslibQuantumOptics.normSqAmp Φ ≤
    PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (PhyslibQuantumOptics.dispMatrix B)
        (PhyslibQuantumOptics.inputState Φ))
```

Hypotheses:

- `hT : ∀ (x : ι), (B x).T = T`

### `PhyslibQuantumOptics.inputState_rephase`

Phases on the input ports act on the biphoton.

```lean
theorem PhyslibQuantumOptics.inputState_rephase.{u_1} {ι : Type u_1} (ph : Fin 2 → ι → ℂ) (Φ : ι → ι → ℂ)
  (p₁ p₂ : Fin 2) (x y : ι) :
  ph p₁ x * ph p₂ y * PhyslibQuantumOptics.inputState Φ (p₁, x) (p₂, y) =
    PhyslibQuantumOptics.inputState (fun x y => ph 0 x * ph 1 y * Φ x y) (p₁, x) (p₂, y)
```

### `PhyslibQuantumOptics.twoPhotonOutGen_inputPhases`

**Input-port phases are a change of biphoton.** If `M x = M₀ x · diag(ph₀ x, ph₁ x)`, the
output equals that of `M₀` on the re-phased input `Φ x y ↦ ph₀(x) ph₁(y) Φ x y`.

```lean
theorem PhyslibQuantumOptics.twoPhotonOutGen_inputPhases.{u_1} {ι : Type u_1}
  (M₀ : ι → Matrix (Fin 2) (Fin 2) ℂ) (ph : Fin 2 → ι → ℂ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.twoPhotonOutGen (fun x => M₀ x * Matrix.diagonal fun p => ph p x)
      (PhyslibQuantumOptics.inputState Φ) =
    PhyslibQuantumOptics.twoPhotonOutGen M₀
      (PhyslibQuantumOptics.inputState fun x y => ph 0 x * ph 1 y * Φ x y)
```

### `PhyslibQuantumOptics.coincProb_outputPhases`

**Output-port phases drop out of coincidences.** If `M x = diag(ph₀ x, ph₁ x) · M₀ x` with
unit-modulus phases, coincidences are those of `M₀`.

```lean
theorem PhyslibQuantumOptics.coincProb_outputPhases.{u_1} {ι : Type u_1} [Fintype ι]
  (M₀ : ι → Matrix (Fin 2) (Fin 2) ℂ) (ph : Fin 2 → ι → ℂ)
  (hph : ∀ (p : Fin 2) (x : ι), Complex.normSq (ph p x) = 1)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (fun x => (Matrix.diagonal fun p => ph p x) * M₀ x) Ψ) =
    PhyslibQuantumOptics.coincProb (PhyslibQuantumOptics.twoPhotonOutGen M₀ Ψ)
```

Hypotheses:

- `hph : ∀ (p : Fin 2) (x : ι), Complex.normSq (ph p x) = 1`
