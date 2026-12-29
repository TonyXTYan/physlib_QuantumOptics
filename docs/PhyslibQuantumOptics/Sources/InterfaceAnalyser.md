# Fluorescence on the atom and counting on the photon

Module `PhyslibQuantumOptics.Sources.InterfaceAnalyser`, source [`PhyslibQuantumOptics/Sources/InterfaceAnalyser.lean`](../../../PhyslibQuantumOptics/Sources/InterfaceAnalyser.lean).

Analyse the spin with a phase and a rotation. On the photon apply a
symmetric retardance, then resolve the resulting Jones components on
rotated axes. The equator has fair singles for any branching ratio.

* `from_ports` derives the recorded law by summing over true ports.
* `local_iff` tests all eight CHSH inequalities for the chosen phases.
* `optimal` maximises the absolute score over equatorial settings for
  gains of the same sign and offsets of the same sign.

Each herald counts. Positive fluorescence and a click in optical port
zero both give false (+1). Optical port zero wins ties. Misses give
true (−1). The two stations act independently given the true ports.

### `PhyslibQuantumOptics.Interface.optical`

Opposite phases ±β/2, followed by resolution along axes rotated
through half the Bloch angle.

```lean
def PhyslibQuantumOptics.Interface.optical (η β : ℝ) : PhyslibQuantumOptics.BeamSplitter
```

Definition:

```lean
def optical (η β : ℝ) : BeamSplitter :=
  cascade (axes (η / 2)) ⟨Circuit.rz (-β)⟩
```

### `PhyslibQuantumOptics.Interface.optical_eq`

```lean
theorem PhyslibQuantumOptics.Interface.optical_eq (η β : ℝ) :
  ↑(PhyslibQuantumOptics.Interface.optical η β).U = PhyslibQuantumMechanics.Circuit.analyser η β
```

### `PhyslibQuantumOptics.Interface.receiver`

Trigger on any count at port zero. A photon arriving at port one
can only trigger this decision through background.

```lean
def PhyslibQuantumOptics.Interface.receiver (D : PhyslibQuantumOptics.Eberhard.Counter) :
  PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def receiver (D : Counter) : Readout :=
  ⟨D.response 1, D.response 0, D.response_mem (by simp), D.response_mem (by simp)⟩
```

### `PhyslibQuantumOptics.Interface.channel`

```lean
theorem PhyslibQuantumOptics.Interface.channel (D : PhyslibQuantumOptics.Eberhard.Counter) (j b : Bool) :
  (PhyslibQuantumOptics.Interface.receiver D).channel (PhyslibQuantumMechanics.Circuit.index j)
      (PhyslibQuantumMechanics.Circuit.index b) =
    D.kernel (!j) !b
```

### `PhyslibQuantumOptics.Interface.both_ports`

The other counter may have different efficiency and background.
Sum over its records, retaining a double click as a positive decision
and a double miss as a negative one.

```lean
theorem PhyslibQuantumOptics.Interface.both_ports (D E : PhyslibQuantumOptics.Eberhard.Counter)
  (j b : Bool) :
  (∑ c, ∑ d, if (!c) = b then D.kernel (!j) c * E.kernel j d else 0) =
    (PhyslibQuantumOptics.Interface.receiver D).channel (PhyslibQuantumMechanics.Circuit.index j)
      (PhyslibQuantumMechanics.Circuit.index b)
```

### `PhyslibQuantumOptics.Interface.gain`

```lean
theorem PhyslibQuantumOptics.Interface.gain (D : PhyslibQuantumOptics.Eberhard.Counter) :
  (PhyslibQuantumOptics.Interface.receiver D).gain = D.gain
```

### `PhyslibQuantumOptics.Interface.offset`

```lean
theorem PhyslibQuantumOptics.Interface.offset (D : PhyslibQuantumOptics.Eberhard.Counter) :
  (PhyslibQuantumOptics.Interface.receiver D).offset = 2 * D.bg + D.gain - 1
```

### `PhyslibQuantumOptics.Interface.equator`

```lean
theorem PhyslibQuantumOptics.Interface.equator.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H) (α β : ℝ) (a b : Bool) :
  s.prob (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) α)
      (↑(PhyslibQuantumOptics.Interface.optical (Real.pi / 2) β).U) a b =
    PhyslibQuantumMechanics.AtomicBell.fair (s.contrast * Real.cos (α + β))
      (PhyslibQuantumMechanics.Circuit.index a) (PhyslibQuantumMechanics.Circuit.index b)
```

### `PhyslibQuantumOptics.Interface.table`

Full recorded table, taking phases in radians.

```lean
def PhyslibQuantumOptics.Interface.table.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table :=
  recorded R (receiver D) (fun x y => s.contrast * cos (A x + B y))
```

### `PhyslibQuantumOptics.Interface.from_ports`

```lean
theorem PhyslibQuantumOptics.Interface.from_ports.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibQuantumOptics.Interface.table s R D A B x y a b =
    ∑ i,
      ∑ j,
        s.prob (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2) (A x))
              (↑(PhyslibQuantumOptics.Interface.optical (Real.pi / 2) (B y)).U) i j *
            R.channel (PhyslibQuantumMechanics.Circuit.index i)
              (PhyslibQuantumMechanics.Circuit.index a) *
          D.kernel (!j) !b
```

### `PhyslibQuantumOptics.Interface.valid`

```lean
theorem PhyslibQuantumOptics.Interface.valid.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibQuantumOptics.Interface.table s R D A B)
```

### `PhyslibQuantumOptics.Interface.no_signal`

```lean
theorem PhyslibQuantumOptics.Interface.no_signal.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibQuantumOptics.Interface.table s R D A B)
```

### `PhyslibQuantumOptics.Interface.score`

```lean
theorem PhyslibQuantumOptics.Interface.score.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Interface.table s R D A B) false false =
    2 * R.offset * (PhyslibQuantumOptics.Interface.receiver D).offset +
      R.gain * D.gain * s.contrast * PhyslibQuantumOptics.PhotonCHSH.phaseScore A B
```

### `PhyslibQuantumOptics.Interface.standard`

Spin phases 0, π/2 and optical phases −π/4, π/4.

```lean
def PhyslibQuantumOptics.Interface.standard.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def standard : Fine.Table := table s R D phaseA phaseB
```

### `PhyslibQuantumOptics.Interface.attained`

```lean
theorem PhyslibQuantumOptics.Interface.attained.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter) :
  PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Interface.standard s R D) false false =
    2 * R.offset * (PhyslibQuantumOptics.Interface.receiver D).offset +
      R.gain * D.gain * s.contrast * (2 * √2)
```

### `PhyslibQuantumOptics.Interface.optimal`

```lean
theorem PhyslibQuantumOptics.Interface.optimal.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (A B : Bool → ℝ) (hg : 0 ≤ R.gain * D.gain)
  (hb : 0 ≤ R.offset * (PhyslibQuantumOptics.Interface.receiver D).offset) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Interface.table s R D A B) false
        false| ≤
    PhyslibQuantumMechanics.Fine.score (PhyslibQuantumOptics.Interface.standard s R D) false false
```

Hypotheses:

- `hg : 0 ≤ R.gain * D.gain`
- `hb : 0 ≤ R.offset * (PhyslibQuantumOptics.Interface.receiver D).offset`

### `PhyslibQuantumOptics.Interface.spin_equivalent`

The equatorial law only depends on the transverse contrast.
A spin pair of the same contrast gives an identical table.

```lean
theorem PhyslibQuantumOptics.Interface.spin_equivalent.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (θ φ : ℝ) (h : PhyslibQuantumMechanics.IonBell.contrast θ φ = s.contrast) :
  PhyslibQuantumOptics.Interface.standard s R D =
    PhyslibQuantumMechanics.IonBell.table R (PhyslibQuantumOptics.Interface.receiver D) θ φ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.IonBell.contrast θ φ = s.contrast`

### `PhyslibQuantumOptics.Interface.local_iff`

```lean
theorem PhyslibQuantumOptics.Interface.local_iff.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter) :
  PhyslibQuantumOptics.Interface.standard s R D ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    |R.offset * (PhyslibQuantumOptics.Interface.receiver D).offset +
          √2 * R.gain * D.gain * s.contrast| ≤
      1
```

### `PhyslibQuantumOptics.Interface.marked`

Orthogonal residual records erase the interference for any two
readouts. No detection threshold or fair sampling is needed.

```lean
theorem PhyslibQuantumOptics.Interface.marked.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (s : PhyslibQuantumOptics.Interface.State H)
  (R : PhyslibQuantumMechanics.AtomicBell.Readout) (D : PhyslibQuantumOptics.Eberhard.Counter)
  (h : inner ℂ s.u s.v = 0) :
  PhyslibQuantumOptics.Interface.standard s R D ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : inner ℂ s.u s.v = 0`
