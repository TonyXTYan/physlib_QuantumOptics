# Two nonzero outputs in an abstract radiation model

Module `PhyslibQuantumOptics.Scattering.DetectorExample`, source [`PhyslibQuantumOptics/Scattering/DetectorExample.lean`](../../../PhyslibQuantumOptics/Scattering/DetectorExample.lean).

A consistency example for the detector theorem. Each of two channels has a
designated source point. A source-free field is locally constant and has zero
amplitude in a channel at its source point, whenever that point belongs to the
source-free region. Thus globally source-free fields vanish. A constant in
one channel is source-free outside its own point and radiates into that channel.

The far field of a field constant outside a bounded set is its value there.
A linear extension defines the map on all fields, as `RadiationModel` requires.
A connected exterior forces local constants to agree, so the extension is
irrelevant on the exterior solutions. This example tests the abstract hypotheses.
It makes no claim about solutions of Maxwell's equations.

### `PhyslibQuantumOptics.DetectorExample.Space`

```lean
abbrev PhyslibQuantumOptics.DetectorExample.Space : Type
```

Definition:

```lean
abbrev Space := Fin 3 → ℝ
```

### `PhyslibQuantumOptics.DetectorExample.Channels`

```lean
abbrev PhyslibQuantumOptics.DetectorExample.Channels : Type
```

Definition:

```lean
abbrev Channels := EuclideanSpace ℂ (Fin 2)
```

### `PhyslibQuantumOptics.DetectorExample.twoSites`

A model of the radiation axioms with two sites and two independent channels.

```lean
def PhyslibQuantumOptics.DetectorExample.twoSites :
  PhyslibQuantumOptics.RadiationModel PhyslibQuantumOptics.DetectorExample.Space
    PhyslibQuantumOptics.DetectorExample.Channels PhyslibQuantumOptics.DetectorExample.Channels
```

Definition:

```lean
def twoSites : RadiationModel Space Channels Channels where
  SourceFree := free
  Outgoing := ⊤
  farField := far
  sourceFree_mono := fun _ h _ hF =>
    ⟨fun x hx => hF.1 x (h hx), fun i hi => hF.2 i (h hi)⟩
  sourceFree_congr := by
    intro U F G hU he hF
    constructor
    · intro x hx
      filter_upwards [hU.mem_nhds hx, hF.1 x hx] with y hy h
      exact (he hy).symm.trans (h.trans (he hx))
    · exact fun i hi => by rw [← he hi, hF.2 i hi]
  sourceFree_union := fun _ _ hF hG =>
    ⟨fun x hx => hx.elim (hF.1 x) (hG.1 x), fun i hi => hi.elim (hF.2 i) (hG.2 i)⟩
  outgoing_congr := fun _ _ _ => Submodule.mem_top
  farField_congr := fun hb he => far_congr hb he
  poynting := by
    intro F _ hF
    have hz : F = 0 := by
      ext x i
      rw [agree isConnected_univ hF (mem_univ x) (mem_univ (site i))]
      exact hF.2 i (mem_univ _)
    rw [hz, map_zero]
  rellich_ucp := by
    intro U F _ hU hb _ hF hz x hx
    have h : EqOn F (fun _ => F x) Uᶜᶜ := by
      rw [compl_compl]
      exact fun _ hy => agree hU hF hy hx
    exact (far_const (F x)).symm.trans ((far_congr hb h).symm.trans hz)
```

### `PhyslibQuantumOptics.DetectorExample.output`

The field on an open ball away from the origin, with the common mask
blocking everything outside the ball.

```lean
def PhyslibQuantumOptics.DetectorExample.output (i : Fin 2) :
  ↥(MeasureTheory.Lp PhyslibQuantumOptics.DetectorExample.Channels 2 MeasureTheory.volume)
```

Definition:

```lean
def output (i : Fin 2) : Lp Channels 2 (volume : Measure Space) :=
  indicatorConstLp 2 open_patch.measurableSet finite_patch (channel i)
```

### `PhyslibQuantumOptics.DetectorExample.output_ne_zero`

Each channel has positive detected power.

```lean
theorem PhyslibQuantumOptics.DetectorExample.output_ne_zero (i : Fin 2) :
  PhyslibQuantumOptics.DetectorExample.output i ≠ 0
```

### `PhyslibQuantumOptics.DetectorExample.output_overlap_lt_one`

The detector theorem applies to these two illuminated channels, one
from each point, after the same aperture.

```lean
theorem PhyslibQuantumOptics.DetectorExample.output_overlap_lt_one :
  ‖PhyslibQuantumOptics.overlap (PhyslibQuantumOptics.DetectorExample.output 0)
        (PhyslibQuantumOptics.DetectorExample.output 1)‖ <
    1
```
