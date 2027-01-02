# A family of displaced parity settings approaching the CHSH supremum

Module `PhyslibQuantumOptics.Sources.CVLimit`, source [`PhyslibQuantumOptics/Sources/CVLimit.lean`](../../../PhyslibQuantumOptics/Sources/CVLimit.lean).

Four equally spaced reflection centres alternate between the two
stations. The spacing shrinks like exp(−r). Three cross-station
distances are one spacing and the fourth is three spacings. The
finite-squeezing correction affects only the two outer adjacent
pairs. All limits below use normalised states at finite r.

### `PhyslibQuantumOptics.CV.spacing`

Spacing in position units, parametrised by the negative logarithm
of the central correlation.

```lean
def PhyslibQuantumOptics.CV.spacing (r w : ℝ) : ℝ
```

Definition:

```lean
def spacing (r w : ℝ) : ℝ := √(2*w) * exp (-r)
```

### `PhyslibQuantumOptics.CV.alice`

First station, with the zero setting nearer to the origin.

```lean
def PhyslibQuantumOptics.CV.alice (r w : ℝ) (x : Bool) : ℝ
```

Definition:

```lean
def alice (r w : ℝ) (x : Bool) : ℝ :=
  if x then 3 * spacing r w / 2 else -spacing r w / 2
```

### `PhyslibQuantumOptics.CV.bob`

Second station reflects the two first-station settings through zero.

```lean
def PhyslibQuantumOptics.CV.bob (r w : ℝ) (y : Bool) : ℝ
```

Definition:

```lean
def bob (r w : ℝ) (y : Bool) : ℝ := -alice r w y
```

### `PhyslibQuantumOptics.CV.layout_score`

Complete four-setting CHSH expression at finite squeezing.

```lean
theorem PhyslibQuantumOptics.CV.layout_score (r w : ℝ) (hw : 0 ≤ w) :
  PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
            (PhyslibQuantumOptics.CV.bob r w false) +
          PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
            (PhyslibQuantumOptics.CV.bob r w true) +
        PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
          (PhyslibQuantumOptics.CV.bob r w false) -
      PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
        (PhyslibQuantumOptics.CV.bob r w true) =
    Real.exp (-w) + 2 * Real.exp (-(1 + 4 * Real.exp (-(4 * r))) * w) - Real.exp (-(9 * w))
```

Hypotheses:

- `hw : 0 ≤ w`

### `PhyslibQuantumOptics.CV.layout_limit`

With the optimal asymptotic spacing these physical scores tend to
(8/3)·3^(−1/8). The sequence uses increasing, finite squeezing.

```lean
theorem PhyslibQuantumOptics.CV.layout_limit :
  have w := Real.log 3 / 8;
  Filter.Tendsto
    (fun r =>
      PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
              (PhyslibQuantumOptics.CV.bob r w false) +
            PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
              (PhyslibQuantumOptics.CV.bob r w true) +
          PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
            (PhyslibQuantumOptics.CV.bob r w false) -
        PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
          (PhyslibQuantumOptics.CV.bob r w true))
    Filter.atTop (nhds (8 / 3 * Real.exp (-Real.log 3 / 8)))
```

### `PhyslibQuantumOptics.CV.layout_sample`

A finite implementation with an exact rational score.

```lean
theorem PhyslibQuantumOptics.CV.layout_sample :
  have r := Real.log 2;
  have w := 4 * Real.log (32 / 31);
  PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
            (PhyslibQuantumOptics.CV.bob r w false) +
          PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w false)
            (PhyslibQuantumOptics.CV.bob r w true) +
        PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
          (PhyslibQuantumOptics.CV.bob r w false) -
      PhyslibQuantumOptics.CV.joint r (PhyslibQuantumOptics.CV.alice r w true)
        (PhyslibQuantumOptics.CV.bob r w true) =
    (31 / 32) ^ 4 + 2 * (31 / 32) ^ 5 - (31 / 32) ^ 36
```
