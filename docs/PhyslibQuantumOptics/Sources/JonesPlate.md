# Jones analysers for two orthogonal photon modes

Module `PhyslibQuantumOptics.Sources.JonesPlate`, source [`PhyslibQuantumOptics/Sources/JonesPlate.lean`](../../../PhyslibQuantumOptics/Sources/JonesPlate.lean).

A polarising beam splitter routes horizontal and vertical amplitudes to
ports zero and one. A retarder first resolves the input along its fast and
slow axes, delays the slow component, then returns to the lab basis.
Port zero is positive. Overall phases of the output rows are immaterial
for detection in these ports.

* `quarter_twice` composes two quarter-wave plates on the same axes.
* `half_matrix` gives the analyser at twice the half-wave plate angle.
* `circular` resolves the two circular components using a quarter-wave
  plate and a half-wave plate before the splitter.
* `slope` implements the real analysers used in the Eberhard family.

The input is a single photon in two orthogonal modes. The elements
are lossless and monochromatic.

### `PhyslibQuantumOptics.PhotonCHSH.Jones`

Jones matrix with output index first.

```lean
abbrev PhyslibQuantumOptics.PhotonCHSH.Jones : Type
```

Definition:

```lean
abbrev Jones := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibQuantumOptics.PhotonCHSH.axes`

Resolve lab amplitudes along an axis and its positive quarter turn.

```lean
def PhyslibQuantumOptics.PhotonCHSH.axes (θ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def axes (θ : ℝ) : BeamSplitter :=
  ⟨⟨!![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      first | linear_combination h | ring⟩⟩
```

### `PhyslibQuantumOptics.PhotonCHSH.delay`

A relative phase on the second component.

```lean
def PhyslibQuantumOptics.PhotonCHSH.delay (δ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def delay (δ : ℝ) : BeamSplitter :=
  ⟨⟨!![(1 : ℂ), 0; 0, Complex.exp (δ * I)], by
    have h : conj (Complex.exp (δ * I)) * Complex.exp (δ * I) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, mul_comm _ (conj _), h]⟩⟩
```

### `PhyslibQuantumOptics.PhotonCHSH.cascade`

The element on the right acts first.

```lean
def PhyslibQuantumOptics.PhotonCHSH.cascade (L R : PhyslibQuantumOptics.BeamSplitter) :
  PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def cascade (L R : BeamSplitter) : BeamSplitter := ⟨L.U * R.U⟩
```

### `PhyslibQuantumOptics.PhotonCHSH.cascade_matrix`

Multiplication in propagation order gives the matrix of the cascade.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.cascade_matrix (L R : PhyslibQuantumOptics.BeamSplitter) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.cascade L R).U = ↑L.U * ↑R.U
```

### `PhyslibQuantumOptics.PhotonCHSH.plate`

Fast axis θ, retardance δ.

```lean
def PhyslibQuantumOptics.PhotonCHSH.plate (θ δ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def plate (θ δ : ℝ) : BeamSplitter :=
  cascade (axes (-θ)) (cascade (delay δ) (axes θ))
```

### `PhyslibQuantumOptics.PhotonCHSH.half`

Half-wave plate at axis θ.

```lean
def PhyslibQuantumOptics.PhotonCHSH.half (θ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def half (θ : ℝ) : BeamSplitter := plate θ pi
```

### `PhyslibQuantumOptics.PhotonCHSH.quarter`

Quarter-wave plate at axis θ.

```lean
def PhyslibQuantumOptics.PhotonCHSH.quarter (θ : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def quarter (θ : ℝ) : BeamSplitter := plate θ (pi / 2)
```

### `PhyslibQuantumOptics.PhotonCHSH.plate_add`

Retardances add when the axes coincide.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.plate_add (θ δ ε : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.cascade (PhyslibQuantumOptics.PhotonCHSH.plate θ δ)
          (PhyslibQuantumOptics.PhotonCHSH.plate θ ε)).U =
    ↑(PhyslibQuantumOptics.PhotonCHSH.plate θ (δ + ε)).U
```

### `PhyslibQuantumOptics.PhotonCHSH.quarter_twice`

Two quarter-wave plates with the same axes act as a half-wave plate.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.quarter_twice (θ : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.cascade (PhyslibQuantumOptics.PhotonCHSH.quarter θ)
          (PhyslibQuantumOptics.PhotonCHSH.quarter θ)).U =
    ↑(PhyslibQuantumOptics.PhotonCHSH.half θ).U
```

### `PhyslibQuantumOptics.PhotonCHSH.half_matrix`

The first row is the projection along 2θ.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.half_matrix (θ : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.half θ).U =
    !![↑(Real.cos (2 * θ)), ↑(Real.sin (2 * θ)); ↑(Real.sin (2 * θ)), -↑(Real.cos (2 * θ))]
```

### `PhyslibQuantumOptics.PhotonCHSH.pbs`

Horizontal and vertical ports of the fixed polarising splitter,
preceded by a half-wave plate. The analyser angle is α.

```lean
def PhyslibQuantumOptics.PhotonCHSH.pbs (α : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def pbs (α : ℝ) : BeamSplitter := half (α / 2)
```

### `PhyslibQuantumOptics.PhotonCHSH.pbs_matrix`

The two rows resolve the incident field along the selected axis and its orthogonal axis.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.pbs_matrix (α : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.pbs α).U =
    !![↑(Real.cos α), ↑(Real.sin α); ↑(Real.sin α), -↑(Real.cos α)]
```

### `PhyslibQuantumOptics.PhotonCHSH.circular`

A quarter-wave plate followed by a diagonal analyser resolves
(H + iV)/√2 and (H − iV)/√2 as output amplitudes.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.circular :
  ↑(PhyslibQuantumOptics.PhotonCHSH.cascade (PhyslibQuantumOptics.PhotonCHSH.pbs (Real.pi / 4))
          (PhyslibQuantumOptics.PhotonCHSH.quarter 0)).U =
    (↑√2 / 2) • !![1, Complex.I; 1, -Complex.I]
```

### `PhyslibQuantumOptics.PhotonCHSH.slope`

A phase reversal on the second output makes the amplitude convention
identical to the analyser of slope t in the Eberhard construction.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.slope (t : ℝ) :
  ↑(PhyslibQuantumOptics.PhotonCHSH.cascade (PhyslibQuantumOptics.PhotonCHSH.delay Real.pi)
          (PhyslibQuantumOptics.PhotonCHSH.pbs (Real.arctan t))).U =
    ↑(PhyslibQuantumOptics.Eberhard.analyser t).U
```
