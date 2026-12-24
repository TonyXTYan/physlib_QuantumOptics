# Hong–Ou–Mandel through a general linear two-port

Module `PhyslibQuantumOptics.LinearOptics.GeneralTwoPort`, source [`PhyslibQuantumOptics/LinearOptics/GeneralTwoPort.lean`](../../../PhyslibQuantumOptics/LinearOptics/GeneralTwoPort.lean).

`HongOuMandel.lean` treats a lossless beam splitter that acts the same way on every internal mode.
Here the two-port is any family of `2 × 2` matrices `M x`, one per internal mode `x`:

* `M x` need not be unitary: a **lossy** splitter (`LossyBeamSplitter.lean`), where the missing
  norm is the probability of absorption or scattering into other modes;
* `M x` may depend on `x`: a **dispersive** splitter (`DispersiveBeamSplitter.lean`), e.g. a
  frequency-dependent splitting ratio or reflection phase.

A photon in internal mode `x` entering port `p` leaves port `q` with amplitude `M x q p`; internal
modes are not mixed (the splitter is diagonal in `x`). This is first quantised: the output
`twoPhotonOutGen M Ψ` is the (unnormalised, if lossy) amplitude of both photons still being in the
two output ports.

## Results

* `twoPhotonOutGen_const` : for a constant unitary this is `twoPhotonOut`.
* `coincProb_outGen` : one photon per input port, joint amplitude `Φ`:
  `P_c = ∑_{x,y} |a(x,y) Φ x y + b(x,y) Φ y x|²` with `a = M x 0 0 · M y 1 1` (both transmitted)
  and `b = M x 0 1 · M y 1 0` (both reflected). This is the coincidence amplitude of the port-`0`
  photon in mode `x` and the port-`1` photon in mode `y`.
* `coincProb_outGen_expand` : `P_c = ∑ (|a|²|Φ x y|² + |b|²|Φ y x|² + 2 Re(conj a · b · conj(Φ x y) Φ y x))`.
* `coincProb_outGen_ge`, `coincProb_outGen_le` : `∑ (|a||Φ x y| - |b||Φ y x|)² ≤ P_c ≤ ∑ (|a||Φ x y| + |b||Φ y x|)²`.
* `coincProb_outGen_const` : constant `M`: `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`.
* `norm_swapInner_le`, `re_swapInner_le` : `|⟪Φ, SΦ⟫| ≤ ‖Φ‖²`.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.twoPhotonOutGen`

A mode-dependent linear two-port acting on both photons: the photon in internal mode `x`
sees the port matrix `M x` (`M x q p`: from input port `p` to output port `q`).

```lean
def PhyslibQuantumOptics.twoPhotonOutGen.{u_1} {ι : Type u_1} (M : ι → Matrix (Fin 2) (Fin 2) ℂ)
  (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : PhyslibQuantumOptics.TwoPhoton ι
```

Definition:

```lean
def twoPhotonOutGen (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Ψ : TwoPhoton ι) : TwoPhoton ι :=
  fun a b => ∑ p₁, ∑ p₂, M a.2 a.1 p₁ * M b.2 b.1 p₂ * Ψ (p₁, a.2) (p₂, b.2)
```

### `PhyslibQuantumOptics.twoPhotonOutGen_const`

A constant unitary two-port is the lossless, non-dispersive beam splitter.

```lean
theorem PhyslibQuantumOptics.twoPhotonOutGen_const.{u_1} {ι : Type u_1}
  (B : PhyslibQuantumOptics.BeamSplitter) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.twoPhotonOutGen (fun x => ↑B.U) Ψ = PhyslibQuantumOptics.twoPhotonOut B Ψ
```

### `PhyslibQuantumOptics.transAmp`

Both-transmitted amplitude `a(x, y) = M x 0 0 · M y 1 1` (port-`0` photon in mode `x`,
port-`1` photon in mode `y`).

```lean
def PhyslibQuantumOptics.transAmp.{u_1} {ι : Type u_1} (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ
```

Definition:

```lean
def transAmp (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ := M x 0 0 * M y 1 1
```

### `PhyslibQuantumOptics.reflAmp`

Both-reflected amplitude `b(x, y) = M x 0 1 · M y 1 0`.

```lean
def PhyslibQuantumOptics.reflAmp.{u_1} {ι : Type u_1} (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ
```

Definition:

```lean
def reflAmp (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) : ℂ := M x 0 1 * M y 1 0
```

### `PhyslibQuantumOptics.twoPhotonOutGen_inputState_01`

```lean
theorem PhyslibQuantumOptics.twoPhotonOutGen_inputState_01.{u_1} {ι : Type u_1}
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) (x y : ι) :
  PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ) (0, x) (1, y) =
    (↑√2)⁻¹ *
      (PhyslibQuantumOptics.transAmp M x y * Φ x y + PhyslibQuantumOptics.reflAmp M x y * Φ y x)
```

### `PhyslibQuantumOptics.twoPhotonOutGen_inputState_10`

```lean
theorem PhyslibQuantumOptics.twoPhotonOutGen_inputState_10.{u_1} {ι : Type u_1}
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) (x y : ι) :
  PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ) (1, x) (0, y) =
    (↑√2)⁻¹ *
      (PhyslibQuantumOptics.transAmp M y x * Φ y x + PhyslibQuantumOptics.reflAmp M y x * Φ x y)
```

### `PhyslibQuantumOptics.coincProb_outGen`

**Coincidences through a general two-port.**
`P_c = ∑_{x,y} |a(x,y) Φ x y + b(x,y) Φ y x|²`.

```lean
theorem PhyslibQuantumOptics.coincProb_outGen.{u_1} {ι : Type u_1} [Fintype ι]
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ)) =
    ∑ x,
      ∑ y,
        Complex.normSq
          (PhyslibQuantumOptics.transAmp M x y * Φ x y + PhyslibQuantumOptics.reflAmp M x y * Φ y x)
```

### `PhyslibQuantumOptics.coincProb_outGen_expand`

Expanded form: `P_c = ∑ (|a|²|Φ x y|² + |b|²|Φ y x|² + 2 Re(conj a · b · conj(Φ x y) Φ y x))`.

```lean
theorem PhyslibQuantumOptics.coincProb_outGen_expand.{u_1} {ι : Type u_1} [Fintype ι]
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ)) =
    ∑ x,
      ∑ y,
        (Complex.normSq (PhyslibQuantumOptics.transAmp M x y) * Complex.normSq (Φ x y) +
            Complex.normSq (PhyslibQuantumOptics.reflAmp M x y) * Complex.normSq (Φ y x) +
          2 *
            ((starRingEnd ℂ) (PhyslibQuantumOptics.transAmp M x y) *
                  PhyslibQuantumOptics.reflAmp M x y *
                ((starRingEnd ℂ) (Φ x y) * Φ y x)).re)
```

### `PhyslibQuantumOptics.coincProb_outGen_ge`

Lower bound: `P_c ≥ ∑ (|a||Φ x y| - |b||Φ y x|)²`. Each pair of modes contributes at least the
square of the difference of its two paths' moduli, whatever the phases.

```lean
theorem PhyslibQuantumOptics.coincProb_outGen_ge.{u_1} {ι : Type u_1} [Fintype ι]
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
  ∑ x,
      ∑ y,
        (‖PhyslibQuantumOptics.transAmp M x y‖ * ‖Φ x y‖ -
            ‖PhyslibQuantumOptics.reflAmp M x y‖ * ‖Φ y x‖) ^
          2 ≤
    PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ))
```

### `PhyslibQuantumOptics.coincProb_outGen_le`

Upper bound: `P_c ≤ ∑ (|a||Φ x y| + |b||Φ y x|)²`.

```lean
theorem PhyslibQuantumOptics.coincProb_outGen_le.{u_1} {ι : Type u_1} [Fintype ι]
  (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen M (PhyslibQuantumOptics.inputState Φ)) ≤
    ∑ x,
      ∑ y,
        (‖PhyslibQuantumOptics.transAmp M x y‖ * ‖Φ x y‖ +
            ‖PhyslibQuantumOptics.reflAmp M x y‖ * ‖Φ y x‖) ^
          2
```

### `PhyslibQuantumOptics.coincProb_outGen_const`

**Constant two-port** (lossy or lossless, no dispersion):
`P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a · b) Re⟪Φ, SΦ⟫`, with `a = M₀₀ M₁₁`, `b = M₀₁ M₁₀`.

```lean
theorem PhyslibQuantumOptics.coincProb_outGen_const.{u_1} {ι : Type u_1} [Fintype ι]
  (M : Matrix (Fin 2) (Fin 2) ℂ) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (fun x => M) (PhyslibQuantumOptics.inputState Φ)) =
    (Complex.normSq (M 0 0 * M 1 1) + Complex.normSq (M 0 1 * M 1 0)) *
        PhyslibQuantumOptics.normSqAmp Φ +
      2 * ((starRingEnd ℂ) (M 0 0 * M 1 1) * (M 0 1 * M 1 0)).re *
        (PhyslibQuantumOptics.swapInner Φ).re
```

### `PhyslibQuantumOptics.norm_swapInner_le`

`|conj(Φ x y) Φ y x| ≤ (|Φ x y|² + |Φ y x|²) / 2`, summed: `|⟪Φ, SΦ⟫| ≤ ‖Φ‖²`.

```lean
theorem PhyslibQuantumOptics.norm_swapInner_le.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) :
  ‖PhyslibQuantumOptics.swapInner Φ‖ ≤ PhyslibQuantumOptics.normSqAmp Φ
```

### `PhyslibQuantumOptics.re_swapInner_le`

```lean
theorem PhyslibQuantumOptics.re_swapInner_le.{u_1} {ι : Type u_1} [Fintype ι] (Φ : ι → ι → ℂ) :
  (PhyslibQuantumOptics.swapInner Φ).re ≤ PhyslibQuantumOptics.normSqAmp Φ
```

### `PhyslibQuantumOptics.neg_normSqAmp_le_re_swapInner`

```lean
theorem PhyslibQuantumOptics.neg_normSqAmp_le_re_swapInner.{u_1} {ι : Type u_1} [Fintype ι]
  (Φ : ι → ι → ℂ) : -PhyslibQuantumOptics.normSqAmp Φ ≤ (PhyslibQuantumOptics.swapInner Φ).re
```
