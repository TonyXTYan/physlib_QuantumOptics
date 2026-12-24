# Lossy beam splitters and Hong–Ou–Mandel

Module `PhyslibQuantumOptics.LinearOptics.LossyBeamSplitter`, source [`PhyslibQuantumOptics/LinearOptics/LossyBeamSplitter.lean`](../../../PhyslibQuantumOptics/LinearOptics/LossyBeamSplitter.lean).

## Model (assumptions, all explicit)

* A **lossy beam splitter** is a `2 × 2` port matrix `M` that is a contraction:
  `∑_q |(M v)_q|² ≤ ∑_p |v_p|²` for every single-photon port amplitude `v`. The missing
  probability is absorption or scattering into modes that are not detected. It acts the same way
  on every internal mode (no dispersion; see `DispersiveBeamSplitter.lean`).
* Two photons, one per input port, joint internal amplitude `Φ`, bucket coincidence detection, as
  in `HongOuMandel.lean`; the output `twoPhotonOutGen` is the amplitude of both photons surviving.

## Results

* `BeamSplitter.isContraction` : a lossless splitter is a contraction (with equality,
  `BeamSplitter.normSq_mulVec`).
* `totalProb_twoPhotonOutGen_le` : both photons survive with probability at most the input one;
  `lossProb_nonneg` : the two-photon loss probability is nonnegative.
* `coincProb_lossy` : `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`,
  `a = M₀₀ M₁₁`, `b = M₀₁ M₁₀`.
* `coincProb_lossy_product`, `hom_visibility_lossy` : product unit modes,
  `P_c = |a|² + |b|² + 2 Re(conj a b) |⟪φ₀, φ₁⟫|²`, visibility
  `V = -2 Re(conj a b) / (|a|² + |b|²) · |⟪φ₀, φ₁⟫|²`; `abs_hom_visibility_lossy_le` : `|V| ≤ |⟪φ₀, φ₁⟫|²`.
* `BeamSplitter.re_conj_trans_refl` : lossless ⟹ `Re(conj a b) = -RT ≤ 0`, so a lossless splitter
  only gives a dip. With loss the sign is free:
* `symmetric`, `isContraction_symmetric_iff` : `[[t, r], [r, t]]` is a lossy splitter iff
  `|t + r| ≤ 1` and `|t - r| ≤ 1` (Barnett et al. 1998: `|t|² + |r|² ± 2 Re(t conj r) ≤ 1`).
* `coincProb_symmetric_identical` : identical photons, `P_c = |t² + r²|² ‖Φ‖²`.
* `hom_peak` : `t = r = 1/2` (the symmetric mode passes, the antisymmetric mode is absorbed):
  identical photons give *twice* the coincidences of orthogonal ones, a HOM peak.

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.IsContraction`

A `2 × 2` port matrix is a contraction: it never increases single-photon probability.

```lean
def PhyslibQuantumOptics.IsContraction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop
```

Definition:

```lean
def IsContraction (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, ∑ q, normSq ((M *ᵥ v) q) ≤ ∑ p, normSq (v p)
```

### `PhyslibQuantumOptics.LossyBeamSplitter`

A lossy two-port beam splitter (no dispersion).

```lean
structure PhyslibQuantumOptics.LossyBeamSplitter : Type
```

Definition:

```lean
structure LossyBeamSplitter where
  /-- The port matrix. -/
  M : Matrix (Fin 2) (Fin 2) ℂ
  /-- It is a contraction. -/
  contraction : IsContraction M
```

### `PhyslibQuantumOptics.BeamSplitter.normSq_mulVec`

A lossless splitter preserves single-photon probability.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.normSq_mulVec (B : PhyslibQuantumOptics.BeamSplitter)
  (v : Fin 2 → ℂ) : ∑ q, Complex.normSq ((↑B.U).mulVec v q) = ∑ p, Complex.normSq (v p)
```

### `PhyslibQuantumOptics.BeamSplitter.isContraction`

```lean
theorem PhyslibQuantumOptics.BeamSplitter.isContraction (B : PhyslibQuantumOptics.BeamSplitter) :
  PhyslibQuantumOptics.IsContraction ↑B.U
```

### `PhyslibQuantumOptics.BeamSplitter.toLossy`

A lossless beam splitter as a (trivially) lossy one.

```lean
def PhyslibQuantumOptics.BeamSplitter.toLossy (B : PhyslibQuantumOptics.BeamSplitter) :
  PhyslibQuantumOptics.LossyBeamSplitter
```

Definition:

```lean
def BeamSplitter.toLossy (B : BeamSplitter) : LossyBeamSplitter := ⟨B.U, B.isContraction⟩
```

### `PhyslibQuantumOptics.totalProb_twoPhotonOutGen_le`

**Loss never creates probability.** Through a lossy splitter (on both photons), the
probability that both photons survive is at most the input probability.

```lean
theorem PhyslibQuantumOptics.totalProb_twoPhotonOutGen_le.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  PhyslibQuantumOptics.totalProb (PhyslibQuantumOptics.twoPhotonOutGen (fun x => L.M) Ψ) ≤
    PhyslibQuantumOptics.totalProb Ψ
```

### `PhyslibQuantumOptics.lossProb`

Probability that at least one photon is lost.

```lean
def PhyslibQuantumOptics.lossProb.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) : ℝ
```

Definition:

```lean
noncomputable def lossProb (L : LossyBeamSplitter) (Ψ : TwoPhoton ι) : ℝ :=
  totalProb Ψ - totalProb (twoPhotonOutGen (fun _ => L.M) Ψ)
```

### `PhyslibQuantumOptics.lossProb_nonneg`

```lean
theorem PhyslibQuantumOptics.lossProb_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (Ψ : PhyslibQuantumOptics.TwoPhoton ι) :
  0 ≤ PhyslibQuantumOptics.lossProb L Ψ
```

### `PhyslibQuantumOptics.LossyBeamSplitter.a`

Both-transmitted amplitude `a = M₀₀ M₁₁` of a lossy splitter.

```lean
def PhyslibQuantumOptics.LossyBeamSplitter.a (L : PhyslibQuantumOptics.LossyBeamSplitter) : ℂ
```

Definition:

```lean
def LossyBeamSplitter.a (L : LossyBeamSplitter) : ℂ := L.M 0 0 * L.M 1 1
```

### `PhyslibQuantumOptics.LossyBeamSplitter.b`

Both-reflected amplitude `b = M₀₁ M₁₀` of a lossy splitter.

```lean
def PhyslibQuantumOptics.LossyBeamSplitter.b (L : PhyslibQuantumOptics.LossyBeamSplitter) : ℂ
```

Definition:

```lean
def LossyBeamSplitter.b (L : LossyBeamSplitter) : ℂ := L.M 0 1 * L.M 1 0
```

### `PhyslibQuantumOptics.coincProb_lossy`

**HOM through a lossy splitter.** `P_c = (|a|² + |b|²) ‖Φ‖² + 2 Re(conj a b) Re⟪Φ, SΦ⟫`.

```lean
theorem PhyslibQuantumOptics.coincProb_lossy.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (Φ : ι → ι → ℂ) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (fun x => L.M) (PhyslibQuantumOptics.inputState Φ)) =
    (Complex.normSq L.a + Complex.normSq L.b) * PhyslibQuantumOptics.normSqAmp Φ +
      2 * ((starRingEnd ℂ) L.a * L.b).re * (PhyslibQuantumOptics.swapInner Φ).re
```

### `PhyslibQuantumOptics.coincProb_lossy_product`

Product unit modes: `P_c = |a|² + |b|² + 2 Re(conj a b) |⟪φ₀, φ₁⟫|²`.

```lean
theorem PhyslibQuantumOptics.coincProb_lossy_product.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (fun x => L.M)
        (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y)) =
    Complex.normSq L.a + Complex.normSq L.b +
      2 * ((starRingEnd ℂ) L.a * L.b).re * ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`

### `PhyslibQuantumOptics.two_abs_re_conj_mul_le`

`2 |Re(conj a b)| ≤ |a|² + |b|²`.

```lean
theorem PhyslibQuantumOptics.two_abs_re_conj_mul_le (a b : ℂ) :
  2 * |((starRingEnd ℂ) a * b).re| ≤ Complex.normSq a + Complex.normSq b
```

### `PhyslibQuantumOptics.hom_visibility_lossy`

**HOM visibility of a lossy splitter**, relative to orthogonal photons (`P_dist = |a|² + |b|²`):
`V = -2 Re(conj a b) / (|a|² + |b|²) · |⟪φ₀, φ₁⟫|²`. Positive `V` is a dip, negative a peak.

```lean
theorem PhyslibQuantumOptics.hom_visibility_lossy.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι) (h₀ : ‖φ₀‖ = 1)
  (h₁ : ‖φ₁‖ = 1) (hP : Complex.normSq L.a + Complex.normSq L.b ≠ 0) :
  (Complex.normSq L.a + Complex.normSq L.b -
        PhyslibQuantumOptics.coincProb
          (PhyslibQuantumOptics.twoPhotonOutGen (fun x => L.M)
            (PhyslibQuantumOptics.inputState fun x y => φ₀.ofLp x * φ₁.ofLp y))) /
      (Complex.normSq L.a + Complex.normSq L.b) =
    -2 * ((starRingEnd ℂ) L.a * L.b).re / (Complex.normSq L.a + Complex.normSq L.b) *
      ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `h₀ : ‖φ₀‖ = 1`
- `h₁ : ‖φ₁‖ = 1`
- `hP : Complex.normSq L.a + Complex.normSq L.b ≠ 0`

### `PhyslibQuantumOptics.abs_hom_visibility_lossy_le`

`|V| ≤ |⟪φ₀, φ₁⟫|²` for any lossy splitter.

```lean
theorem PhyslibQuantumOptics.abs_hom_visibility_lossy_le.{u_1} {ι : Type u_1} [Fintype ι]
  (L : PhyslibQuantumOptics.LossyBeamSplitter) (φ₀ φ₁ : EuclideanSpace ℂ ι)
  (hP : 0 < Complex.normSq L.a + Complex.normSq L.b) :
  |-2 * ((starRingEnd ℂ) L.a * L.b).re / (Complex.normSq L.a + Complex.normSq L.b) *
        ‖inner ℂ φ₀ φ₁‖ ^ 2| ≤
    ‖inner ℂ φ₀ φ₁‖ ^ 2
```

Hypotheses:

- `hP : 0 < Complex.normSq L.a + Complex.normSq L.b`

### `PhyslibQuantumOptics.BeamSplitter.re_conj_trans_refl`

Lossless splitter: `Re(conj a b) = -RT ≤ 0`, so only a dip is possible.

```lean
theorem PhyslibQuantumOptics.BeamSplitter.re_conj_trans_refl (B : PhyslibQuantumOptics.BeamSplitter) :
  ((starRingEnd ℂ) B.toLossy.a * B.toLossy.b).re = -(B.R * B.T)
```

### Symmetric lossy splitter

### `PhyslibQuantumOptics.symmetricMatrix`

The symmetric port matrix `[[t, r], [r, t]]`.

```lean
def PhyslibQuantumOptics.symmetricMatrix (t r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def symmetricMatrix (t r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, r; r, t]
```

### `PhyslibQuantumOptics.isContraction_symmetric_iff`

**Barnett's condition.** `[[t, r], [r, t]]` is a lossy beam splitter iff
`|t + r| ≤ 1` and `|t - r| ≤ 1`.

```lean
theorem PhyslibQuantumOptics.isContraction_symmetric_iff (t r : ℂ) :
  PhyslibQuantumOptics.IsContraction (PhyslibQuantumOptics.symmetricMatrix t r) ↔
    ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1
```

### `PhyslibQuantumOptics.symmetric`

The symmetric lossy splitter, given Barnett's condition.

```lean
def PhyslibQuantumOptics.symmetric (t r : ℂ) (h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1) :
  PhyslibQuantumOptics.LossyBeamSplitter
```

Definition:

```lean
def symmetric (t r : ℂ) (h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1) : LossyBeamSplitter :=
  ⟨symmetricMatrix t r, (isContraction_symmetric_iff t r).2 h⟩
```

### `PhyslibQuantumOptics.coincProb_symmetric_identical`

Identical photons (`Φ y x = Φ x y`) through a symmetric splitter:
`P_c = |t² + r²|² ‖Φ‖²` (the two paths add with amplitude `t² + r²`).

```lean
theorem PhyslibQuantumOptics.coincProb_symmetric_identical.{u_1} {ι : Type u_1} [Fintype ι] (t r : ℂ)
  (h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1) (Φ : ι → ι → ℂ) (hΦ : ∀ (x y : ι), Φ y x = Φ x y) :
  PhyslibQuantumOptics.coincProb
      (PhyslibQuantumOptics.twoPhotonOutGen (fun x => (PhyslibQuantumOptics.symmetric t r h).M)
        (PhyslibQuantumOptics.inputState Φ)) =
    Complex.normSq (t ^ 2 + r ^ 2) * PhyslibQuantumOptics.normSqAmp Φ
```

Hypotheses:

- `h : ‖t + r‖ ≤ 1 ∧ ‖t - r‖ ≤ 1`
- `hΦ : ∀ (x y : ι), Φ y x = Φ x y`

### `PhyslibQuantumOptics.halfAbsorbing`

The splitter `t = r = 1/2`: the symmetric port mode passes, the antisymmetric one is absorbed.

```lean
def PhyslibQuantumOptics.halfAbsorbing : PhyslibQuantumOptics.LossyBeamSplitter
```

Definition:

```lean
noncomputable def halfAbsorbing : LossyBeamSplitter :=
  symmetric (1 / 2) (1 / 2) (by norm_num)
```

### `PhyslibQuantumOptics.hom_peak`

**HOM peak.** Through `halfAbsorbing`, identical unit photons give coincidence probability
`1/4`, twice the `1/8` of orthogonal photons: loss can turn the dip into a peak.

```lean
theorem PhyslibQuantumOptics.hom_peak.{u_1} {ι : Type u_1} [Fintype ι] (φ ψ : EuclideanSpace ℂ ι)
  (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (hφψ : inner ℂ φ ψ = 0) :
  PhyslibQuantumOptics.coincProb
        (PhyslibQuantumOptics.twoPhotonOutGen (fun x => PhyslibQuantumOptics.halfAbsorbing.M)
          (PhyslibQuantumOptics.inputState fun x y => φ.ofLp x * φ.ofLp y)) =
      1 / 4 ∧
    PhyslibQuantumOptics.coincProb
        (PhyslibQuantumOptics.twoPhotonOutGen (fun x => PhyslibQuantumOptics.halfAbsorbing.M)
          (PhyslibQuantumOptics.inputState fun x y => φ.ofLp x * ψ.ofLp y)) =
      1 / 8
```

Hypotheses:

- `hφ : ‖φ‖ = 1`
- `hψ : ‖ψ‖ = 1`
- `hφψ : inner ℂ φ ψ = 0`
