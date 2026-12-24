# Mode overlap and the Cauchy–Schwarz equality case

Module `PhyslibQuantumOptics.ModeOverlap.Overlap`, source [`PhyslibQuantumOptics/ModeOverlap/Overlap.lean`](../../../PhyslibQuantumOptics/ModeOverlap/Overlap.lean).

Two conventions, both provided:

* `overlap a b = ⟪a, b⟫ / (‖a‖ ‖b‖)`, i.e. `⟨a|b⟩ / (‖a‖ ‖b‖)` in bra–ket notation. This is the
  canonical one: it follows Mathlib's inner product (conjugate-linear in the first slot), and all
  downstream results are stated with it.
* `overlapRev a b = overlap b a = ⟨b|a⟩ / (‖a‖ ‖b‖)`, the projection of `a` onto `b`
  (`𝒪 = ⟨Φ₂|Φ₁⟩` for `overlapRev Φ₁ Φ₂`). `overlapRev_apply` (simp) rewrites it to `overlap`.

The two are complex conjugates (`overlap_comm`, `overlapRev_eq_conj`), so they have the same modulus
(`norm_overlap_comm`, `norm_overlapRev`) and every `|𝒪|` result holds for either.

* `norm_overlap_le_one` : `|𝒪| ≤ 1`.
* `norm_overlap_eq_one_iff` : `|𝒪| = 1` iff the amplitudes are nonzero and proportional.
* `norm_inner_eq_one_iff_eq_phase_smul` : for unit vectors, `|⟪u, v⟫| = 1` iff `v = e^{iθ} u`.

Both are `0` if either amplitude is `0`. All results here are fully proved (no `sorry`, no extra
axioms) and are general enough to upstream to Physlib.

### `PhyslibQuantumOptics.overlap`

Normalised overlap `⟨a|b⟩ / (‖a‖ ‖b‖) = ⟪a, b⟫ / (‖a‖ ‖b‖)` of two amplitudes.

```lean
def PhyslibQuantumOptics.overlap.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (a b : H) : ℂ
```

Definition:

```lean
noncomputable def overlap (a b : H) : ℂ := ⟪a, b⟫ / (‖a‖ * ‖b‖)
```

### `PhyslibQuantumOptics.overlapRev`

The reversed convention `⟨b|a⟩ / (‖a‖ ‖b‖)`, the projection of `a` onto `b`.

```lean
def PhyslibQuantumOptics.overlapRev.{u_1} {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (a b : H) : ℂ
```

Definition:

```lean
noncomputable def overlapRev (a b : H) : ℂ := overlap b a
```

### `PhyslibQuantumOptics.overlapRev_apply`

```lean
theorem PhyslibQuantumOptics.overlapRev_apply.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  PhyslibQuantumOptics.overlapRev a b = PhyslibQuantumOptics.overlap b a
```

### `PhyslibQuantumOptics.overlap_comm`

Swapping the arguments conjugates the overlap.

```lean
theorem PhyslibQuantumOptics.overlap_comm.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  PhyslibQuantumOptics.overlap b a = (starRingEnd ℂ) (PhyslibQuantumOptics.overlap a b)
```

### `PhyslibQuantumOptics.overlapRev_eq_conj`

```lean
theorem PhyslibQuantumOptics.overlapRev_eq_conj.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  PhyslibQuantumOptics.overlapRev a b = (starRingEnd ℂ) (PhyslibQuantumOptics.overlap a b)
```

### `PhyslibQuantumOptics.norm_overlap_comm`

```lean
theorem PhyslibQuantumOptics.norm_overlap_comm.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  ‖PhyslibQuantumOptics.overlap b a‖ = ‖PhyslibQuantumOptics.overlap a b‖
```

### `PhyslibQuantumOptics.norm_overlapRev`

```lean
theorem PhyslibQuantumOptics.norm_overlapRev.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  ‖PhyslibQuantumOptics.overlapRev a b‖ = ‖PhyslibQuantumOptics.overlap a b‖
```

### `PhyslibQuantumOptics.norm_overlap_le_one`

```lean
theorem PhyslibQuantumOptics.norm_overlap_le_one.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) : ‖PhyslibQuantumOptics.overlap a b‖ ≤ 1
```

### `PhyslibQuantumOptics.norm_overlap_eq_one_iff`

Equality case of Cauchy–Schwarz: unit-modulus overlap iff the amplitudes are proportional.

```lean
theorem PhyslibQuantumOptics.norm_overlap_eq_one_iff.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  ‖PhyslibQuantumOptics.overlap a b‖ = 1 ↔ a ≠ 0 ∧ ∃ c, c ≠ 0 ∧ b = c • a
```

### `PhyslibQuantumOptics.norm_overlap_lt_one_of_not_proportional`

If `b` is never a multiple of `a` then the overlap is strictly below one.

```lean
theorem PhyslibQuantumOptics.norm_overlap_lt_one_of_not_proportional.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a b : H} (h : ∀ (c : ℂ), b ≠ c • a) :
  ‖PhyslibQuantumOptics.overlap a b‖ < 1
```

Hypotheses:

- `h : ∀ (c : ℂ), b ≠ c • a`

### `PhyslibQuantumOptics.norm_overlapRev_le_one`

```lean
theorem PhyslibQuantumOptics.norm_overlapRev_le_one.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) : ‖PhyslibQuantumOptics.overlapRev a b‖ ≤ 1
```

### `PhyslibQuantumOptics.norm_overlapRev_eq_one_iff`

```lean
theorem PhyslibQuantumOptics.norm_overlapRev_eq_one_iff.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a b : H) :
  ‖PhyslibQuantumOptics.overlapRev a b‖ = 1 ↔ a ≠ 0 ∧ ∃ c, c ≠ 0 ∧ b = c • a
```

### `PhyslibQuantumOptics.norm_inner_eq_one_iff_eq_phase_smul`

Unit vectors: `|⟪u, v⟫| = 1` iff `v` is `u` times a phase.

```lean
theorem PhyslibQuantumOptics.norm_inner_eq_one_iff_eq_phase_smul.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
  ‖inner ℂ u v‖ = 1 ↔ ∃ c, ‖c‖ = 1 ∧ v = c • u
```

Hypotheses:

- `hu : ‖u‖ = 1`
- `hv : ‖v‖ = 1`
