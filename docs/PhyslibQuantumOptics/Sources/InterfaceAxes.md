# Arbitrary spin axes and photon polarisations

Module `PhyslibQuantumOptics.Sources.InterfaceAxes`, source [`PhyslibQuantumOptics/Sources/InterfaceAxes.lean`](../../../PhyslibQuantumOptics/Sources/InterfaceAxes.lean).

With ideal readout the Z correlation is one even when a residual mode
partially distinguishes the two branches. Transverse coherence need not
exceed the equatorial threshold for violation. A pair of tilted optical
axes makes use of the Z correlation as well.

* `State.tilted_score` evaluates these settings.
* `State.maximum` proves optimality over every pair of angles on each
  side, with no purity assumption on the reduced two-qubit state.
* `State.violation_iff` tests existence of a violation by the fidelity
  after phase compensation.
* `State.all_local_iff` identifies exactly the sources for which all
  such experiments give local tables.

The optimum is for the emitted pair before either readout channel.
It does not optimise in the presence of loss or background counts.

### `PhyslibQuantumOptics.Interface.State.settings`

Count both ports of each perfect analyser on every emission.

```lean
def PhyslibQuantumOptics.Interface.State.settings.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def settings : Fine.Table := fun x y a b =>
  s.prob (Circuit.analyser (θ x) (α x)) ((optical (η y) (β y)).U : Jones) a b
```

### `PhyslibQuantumOptics.Interface.State.valid`

```lean
theorem PhyslibQuantumOptics.Interface.State.valid.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (s.settings θ α η β)
```

### `PhyslibQuantumOptics.Interface.State.no_signal`

```lean
theorem PhyslibQuantumOptics.Interface.State.no_signal.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (s.settings θ α η β)
```

### `PhyslibQuantumOptics.Interface.State.corr`

```lean
theorem PhyslibQuantumOptics.Interface.State.corr.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (s.settings θ α η β) x y =
    Real.cos (θ x) * Real.cos (η y) +
      s.contrast * Real.sin (θ x) * Real.sin (η y) * Real.cos (α x + β y)
```

### `PhyslibQuantumOptics.Interface.State.tilted`

Measure Z or X on the atom. Tilt the Jones analyser by opposite
angles from Z, according to the transverse coherence.

```lean
def PhyslibQuantumOptics.Interface.State.tilted.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def tilted : Fine.Table :=
  s.settings Circuit.alice 0 (fun y => if y then -arctan s.contrast else arctan s.contrast) 0
```

### `PhyslibQuantumOptics.Interface.State.tilted_score`

```lean
theorem PhyslibQuantumOptics.Interface.State.tilted_score.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  PhyslibQuantumMechanics.Fine.score s.tilted false false = 2 * √(1 + s.contrast ^ 2)
```

### `PhyslibQuantumOptics.Interface.State.tensor`

The same residual mode can reduce both transverse components but
leaves the correlation of the branch labels untouched.

```lean
def PhyslibQuantumOptics.Interface.State.tensor.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  PhyslibQuantumMechanics.TwoQubit.Tensor
```

Definition:

```lean
def tensor : Tensor where
  toFun b := !₂[s.contrast * b 0, -s.contrast * b 1, b 2]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring
```

### `PhyslibQuantumOptics.Interface.State.tensor_corr`

```lean
theorem PhyslibQuantumOptics.Interface.State.tensor_corr.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (s.settings θ α η β) x y =
    inner ℝ (PhyslibQuantumMechanics.SpinBell.axis (θ x) (α x))
      (s.tensor (PhyslibQuantumMechanics.SpinBell.axis (η y) (β y)))
```

### `PhyslibQuantumOptics.Interface.State.bound`

Bound the absolute score of any actual spin and optical settings.

```lean
theorem PhyslibQuantumOptics.Interface.State.bound.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (θ α η β : Bool → ℝ) :
  |PhyslibQuantumMechanics.Fine.score (s.settings θ α η β) false false| ≤ 2 * √(1 + s.contrast ^ 2)
```

### `PhyslibQuantumOptics.Interface.State.maximum`

The exact ideal projective optimum, attained by the tilted table.

```lean
theorem PhyslibQuantumOptics.Interface.State.maximum.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  IsGreatest
    {S | ∃ θ α η β, |PhyslibQuantumMechanics.Fine.score (s.settings θ α η β) false false| = S}
    (2 * √(1 + s.contrast ^ 2))
```

### `PhyslibQuantumOptics.Interface.State.violation_iff`

Any nonzero residual coherence suffices with ideal projective
measurements. At zero coherence the best possible score is two.

```lean
theorem PhyslibQuantumOptics.Interface.State.violation_iff.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  (∃ θ α η β, 2 < |PhyslibQuantumMechanics.Fine.score (s.settings θ α η β) false false|) ↔
    1 / 2 < s.fidelity
```

### `PhyslibQuantumOptics.Interface.State.all_local_iff`

Locality for every choice of two projective axes per side is
equivalent to orthogonal residual records, including an absent branch.
Here each setting pair has perfect readout.

```lean
theorem PhyslibQuantumOptics.Interface.State.all_local_iff.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) :
  (∀ (θ α η β : Bool → ℝ), s.settings θ α η β ∈ PhyslibQuantumMechanics.Fine.localPolytope) ↔
    inner ℂ s.u s.v = 0
```
