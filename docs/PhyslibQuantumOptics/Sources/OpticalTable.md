# Optical click laws as binary Bell tables

Module `PhyslibQuantumOptics.Sources.OpticalTable`, source [`PhyslibQuantumOptics/Sources/OpticalTable.lean`](../../../PhyslibQuantumOptics/Sources/OpticalTable.lean).

A click at the designated port scores true, a miss or any other result
scores false. Each herald yields a pair of bits. The Clauser–Horne score
is one quarter of the excess above two in the signed CHSH score.

* `Law.local_iff_polytope` identifies the optical hidden-state model
  with the convex hull of the sixteen deterministic answer plans.
* `Law.local_iff_facets` gives an exact test using all eight inequalities.
* `Law.records` puts a probability measure on both settings and both
  answers, sampling the four setting pairs uniformly.

No independence between the two observed outputs is assumed. In a local
model they factor only conditionally on the hidden state. Uniform sampling
in the alternative law does not certify independence of a setting source
from a hypothetical local device.

### `PhyslibQuantumOptics.Eberhard.Law.valid`

The probabilities given each setting pair form a valid table.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.valid (p : PhyslibQuantumOptics.Eberhard.Law) :
  PhyslibQuantumMechanics.Fine.Valid p.cell
```

### `PhyslibQuantumOptics.Eberhard.Law.noSignalling`

The recorded probabilities of misses as well as clicks are
independent of the remote setting.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.noSignalling (p : PhyslibQuantumOptics.Eberhard.Law) :
  PhyslibQuantumMechanics.Fine.NoSignalling p.cell
```

### `PhyslibQuantumOptics.Eberhard.Law.corr_eq`

The correlation of the signed bits in terms of singles and the coincidence.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.corr_eq (p : PhyslibQuantumOptics.Eberhard.Law) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr p.cell x y =
    1 - 2 * p.alice x - 2 * p.bob y + 4 * p.cell x y true true
```

### `PhyslibQuantumOptics.Eberhard.Law.score_eq`

Relate the signed CHSH combination and the Clauser–Horne expression
for the same records.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.score_eq (p : PhyslibQuantumOptics.Eberhard.Law) :
  PhyslibQuantumMechanics.Fine.score p.cell false false = 2 + 4 * p.ch
```

### `PhyslibQuantumOptics.Eberhard.Law.local_iff_polytope`

Matching the single and coincidence rates by a common local model
is equivalent to membership in the full binary local polytope.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.local_iff_polytope (p : PhyslibQuantumOptics.Eberhard.Law) :
  p.IsLocal ↔ p.cell ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.Eberhard.Law.local_iff_facets`

Fine's theorem for an optical law, including all detector outcomes.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.local_iff_facets (p : PhyslibQuantumOptics.Eberhard.Law) :
  p.IsLocal ↔ PhyslibQuantumMechanics.Fine.Facets p.cell
```

## The input to the sequential test

### `PhyslibQuantumOptics.Eberhard.Law.records`

Recorded settings and both station bits under uniform independent settings.

```lean
def PhyslibQuantumOptics.Eberhard.Law.records (p : PhyslibQuantumOptics.Eberhard.Law) :
  MeasureTheory.Measure PhyslibQuantumMechanics.CHSH.Record
```

Definition:

```lean
def records : Measure CHSH.Record := p.pmf.toMeasure
```

### `PhyslibQuantumOptics.Eberhard.Law.records_probability`

The four setting pairs and their outputs have total mass one.

```lean
instance PhyslibQuantumOptics.Eberhard.Law.records_probability (p : PhyslibQuantumOptics.Eberhard.Law) :
  MeasureTheory.IsProbabilityMeasure p.records
```

### `PhyslibQuantumOptics.Eberhard.Law.records_atom`

One fourth of each conditional probability enters the record law.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.records_atom (p : PhyslibQuantumOptics.Eberhard.Law)
  (x y a b : Bool) : p.records.real {((x, y), a, b)} = p.cell x y a b / 4
```

### `PhyslibQuantumOptics.Eberhard.Law.records_score`

Expected game score under the optical record law.

```lean
theorem PhyslibQuantumOptics.Eberhard.Law.records_score (p : PhyslibQuantumOptics.Eberhard.Law) :
  ∫ (z : PhyslibQuantumMechanics.CHSH.Record), PhyslibQuantumMechanics.CHSH.score z ∂p.records =
    p.winProb
```

### `PhyslibQuantumOptics.Eberhard.example_outside`

The optical example lies outside the local polytope.

```lean
theorem PhyslibQuantumOptics.Eberhard.example_outside :
  PhyslibQuantumOptics.Eberhard.exampleLaw.cell ∉ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibQuantumOptics.Eberhard.product_inside`

A product input with independent local detector channels lies inside.

```lean
theorem PhyslibQuantumOptics.Eberhard.product_inside (A B : PhyslibQuantumOptics.Eberhard.Counter) :
  ((PhyslibQuantumOptics.Eberhard.source 0).read A B).cell ∈
    PhyslibQuantumMechanics.Fine.localPolytope
```
