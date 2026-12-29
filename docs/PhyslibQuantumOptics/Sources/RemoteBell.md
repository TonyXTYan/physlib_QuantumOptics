# Remote CHSH with an optical herald and two atomic readouts

Module `PhyslibQuantumOptics.Sources.RemoteBell`, source [`PhyslibQuantumOptics/Sources/RemoteBell.lean`](../../../PhyslibQuantumOptics/Sources/RemoteBell.lean).

After the central flag, both endpoints choose equatorial spin bases.
The two local fluorescence channels act independently on the latent
spin outcomes. Every flagged trial contributes, even on two misses.

* `Setup.from_herald` derives the recorded bits from the optical
  projection and both local channels.
* `Setup.local_iff` tests all eight inequalities for the chosen settings.
  `Setup.optimal` concerns equatorial analysers only.
* `design_win`, `design_fidelity` and `design_success` distinguish the
  game conditional on a flag, the state fidelity and the rate per attempt.

Before-choice flagging is a protocol assumption. The probability model
does not certify timing or independent setting choices in an experiment.

### `PhyslibQuantumOptics.Remote.Setup.table`

Atomic decisions on the heralded ensemble, including accidental flags.

```lean
def PhyslibQuantumOptics.Remote.Setup.table (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table :=
  recorded A B (fun x y => S.visibility * cos (Circuit.alice x + -Circuit.bob y))
```

### `PhyslibQuantumOptics.Remote.Setup.from_herald`

Both response matrices act on the entire conditional table.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.from_herald.{u_1} (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) {ι : Type u_1} [Fintype ι]
  (f g : EuclideanSpace ℂ ι) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
  (hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode) (x y a b : Bool) :
  S.table A B x y a b =
    ∑ r,
      ∑ t,
        S.flagged
                (PhyslibQuantumOptics.Remote.spin f g
                  (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2)
                    (PhyslibQuantumMechanics.Circuit.alice x))
                  (PhyslibQuantumMechanics.Circuit.analyser (Real.pi / 2)
                    (-PhyslibQuantumMechanics.Circuit.bob y))
                  r t) /
              S.success *
            A.channel (PhyslibQuantumMechanics.Circuit.index r)
              (PhyslibQuantumMechanics.Circuit.index a) *
          B.channel (PhyslibQuantumMechanics.Circuit.index t)
            (PhyslibQuantumMechanics.Circuit.index b)
```

Hypotheses:

- `hf : ‖f‖ = 1`
- `hg : ‖g‖ = 1`
- `hm : PhyslibQuantumOptics.Remote.overlapSq f g = ↑S.mode`

### `PhyslibQuantumOptics.Remote.Setup.equivalent`

Equality of equatorial data with a matched-contrast ion experiment.
No equivalence of the full states or of preparation rates is asserted.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.equivalent (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (θ φ : ℝ)
  (h : PhyslibQuantumMechanics.IonBell.contrast θ φ = S.visibility) :
  S.table A B = PhyslibQuantumMechanics.IonBell.table A B θ φ
```

Hypotheses:

- `h : PhyslibQuantumMechanics.IonBell.contrast θ φ = S.visibility`

### `PhyslibQuantumOptics.Remote.Setup.valid`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.valid (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) :
  PhyslibQuantumMechanics.Fine.Valid (S.table A B)
```

### `PhyslibQuantumOptics.Remote.Setup.no_signal`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.no_signal (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) :
  PhyslibQuantumMechanics.Fine.NoSignalling (S.table A B)
```

### `PhyslibQuantumOptics.Remote.Setup.score`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.score (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) :
  PhyslibQuantumMechanics.Fine.score (S.table A B) false false =
    2 * A.offset * B.offset + 2 * √2 * A.gain * B.gain * S.visibility
```

### `PhyslibQuantumOptics.Remote.Setup.local_iff`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.local_iff (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) :
  S.table A B ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    |A.offset * B.offset + √2 * A.gain * B.gain * S.visibility| ≤ 1
```

### `PhyslibQuantumOptics.Remote.Setup.control`

Distinguishable photons or a pure background sample give a local
table under arbitrary local readout errors.

```lean
theorem PhyslibQuantumOptics.Remote.Setup.control (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (h : ↑S.mode = 0 ∨ S.survive = 0) :
  S.table A B ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : ↑S.mode = 0 ∨ S.survive = 0`

### `PhyslibQuantumOptics.Remote.Setup.observedCorr`

Correlation of the recorded outcomes at arbitrary azimuths.

```lean
def PhyslibQuantumOptics.Remote.Setup.observedCorr (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (p q : ℝ) : ℝ
```

Definition:

```lean
def observedCorr (p q : ℝ) : ℝ :=
  Bell.corr (observed A B (fair (S.visibility * cos (p + q))))
```

### `PhyslibQuantumOptics.Remote.Setup.optimal`

```lean
theorem PhyslibQuantumOptics.Remote.Setup.optimal (S : PhyslibQuantumOptics.Remote.Setup)
  (A B : PhyslibQuantumMechanics.AtomicBell.Readout) (hg : 0 ≤ A.gain * B.gain)
  (hb : 0 ≤ A.offset * B.offset) (p p' q q' : ℝ) :
  |PhyslibQuantumMechanics.Bell.bellS (S.observedCorr A B) p p' q q'| ≤
    PhyslibQuantumMechanics.Fine.score (S.table A B) false false
```

Hypotheses:

- `hg : 0 ≤ A.gain * B.gain`
- `hb : 0 ≤ A.offset * B.offset`

### `PhyslibQuantumOptics.Remote.perfect`

Matched packets, perfect transport and no false flags.

```lean
def PhyslibQuantumOptics.Remote.perfect : PhyslibQuantumOptics.Remote.Setup
```

Definition:

```lean
def perfect : Setup :=
  ⟨⟨1, by norm_num [Set.mem_Icc]⟩, ⟨1, by norm_num [Set.mem_Icc]⟩,
    ⟨0, by norm_num [Set.mem_Icc]⟩, ⟨1, by norm_num [Set.mem_Icc]⟩, by norm_num⟩
```

### `PhyslibQuantumOptics.Remote.ideal`

```lean
def PhyslibQuantumOptics.Remote.ideal : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def ideal : Fine.Table := perfect.table .ideal .ideal
```

### `PhyslibQuantumOptics.Remote.ideal_eq`

```lean
theorem PhyslibQuantumOptics.Remote.ideal_eq :
  PhyslibQuantumOptics.Remote.ideal = PhyslibQuantumMechanics.Circuit.ideal
```

### `PhyslibQuantumOptics.Remote.exampleSetup`

Unequal arm transmissions of 80% and 50%, a 1/600 chance of a
false flag conditional on loss, and 99% two-photon interference visibility.

```lean
def PhyslibQuantumOptics.Remote.exampleSetup : PhyslibQuantumOptics.Remote.Setup
```

Definition:

```lean
def exampleSetup : Setup :=
  ⟨⟨4/5, by norm_num [Set.mem_Icc]⟩, ⟨1/2, by norm_num [Set.mem_Icc]⟩,
    ⟨1/600, by norm_num [Set.mem_Icc]⟩, ⟨99/100, by norm_num [Set.mem_Icc]⟩, by norm_num⟩
```

### `PhyslibQuantumOptics.Remote.design_success`

```lean
theorem PhyslibQuantumOptics.Remote.design_success :
  PhyslibQuantumOptics.Remote.exampleSetup.success = 101 / 1000
```

### `PhyslibQuantumOptics.Remote.design_fidelity`

```lean
theorem PhyslibQuantumOptics.Remote.design_fidelity :
  PhyslibQuantumOptics.Remote.exampleSetup.fidelity = 399 / 404
```

### `PhyslibQuantumOptics.Remote.design_visibility`

```lean
theorem PhyslibQuantumOptics.Remote.design_visibility :
  PhyslibQuantumOptics.Remote.exampleSetup.visibility = 99 / 101
```

### `PhyslibQuantumOptics.Remote.aliceReadout`

Alice's bright trigger probability is 99% and her dark trigger probability is 1%.

```lean
def PhyslibQuantumOptics.Remote.aliceReadout : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def aliceReadout : Readout :=
  ⟨99/100, 1/100, by norm_num [Set.mem_Icc], by norm_num [Set.mem_Icc]⟩
```

### `PhyslibQuantumOptics.Remote.bobReadout`

Bob has a 98% bright trigger probability and a 1% dark trigger probability.

```lean
def PhyslibQuantumOptics.Remote.bobReadout : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def bobReadout : Readout := calibrated
```

### `PhyslibQuantumOptics.Remote.robust`

```lean
theorem PhyslibQuantumOptics.Remote.robust (S : PhyslibQuantumOptics.Remote.Setup)
  (hv : 98 / 100 ≤ S.visibility) :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game
      (S.table PhyslibQuantumOptics.Remote.aliceReadout PhyslibQuantumOptics.Remote.bobReadout)
```

Hypotheses:

- `hv : 98 / 100 ≤ S.visibility`

### `PhyslibQuantumOptics.Remote.design`

```lean
def PhyslibQuantumOptics.Remote.design : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def design : Fine.Table := exampleSetup.table aliceReadout bobReadout
```

### `PhyslibQuantumOptics.Remote.design_valid`

```lean
theorem PhyslibQuantumOptics.Remote.design_valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibQuantumOptics.Remote.design
```

### `PhyslibQuantumOptics.Remote.design_win`

```lean
theorem PhyslibQuantumOptics.Remote.design_win :
  81 / 100 ≤ PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibQuantumOptics.Remote.design
```
