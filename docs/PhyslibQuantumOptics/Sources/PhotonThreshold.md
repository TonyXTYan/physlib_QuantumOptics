# Exact local threshold with visibility, finite extinction and loss

Module `PhyslibQuantumOptics.Sources.PhotonThreshold`, source [`PhyslibQuantumOptics/Sources/PhotonThreshold.lean`](../../../PhyslibQuantumOptics/Sources/PhotonThreshold.lean).

For a fixed readout, let C be the contrast after all channels and d the
product of the two counter biases. Every choice of four path phases
gives a local table exactly when |d| + √2 C ≤ 1. The same criterion holds
for every choice of four linear polarisation analysers on Φ⁺.

* `path_local_iff` checks all eight facets at all path phases.
* `polarisation_local_iff` transports the criterion through the equivalence
  of the complete tables.
* `clean_iff` isolates visibility and routing errors for perfect counters.

The local hidden-state model may depend on which four settings make
up the experiment. The result makes no assertion of a single local
model on the continuum of all angles.

### `PhyslibQuantumOptics.PhotonCHSH.Setup.path_local_iff`

Exact boundary for locality of every four-setting path test.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.path_local_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  (∀ (A B : Bool → ℝ), (s.recorded (PhyslibQuantumOptics.PhotonCHSH.path A B)).IsLocal) ↔
    |PhyslibQuantumOptics.PhotonCHSH.bias s.A * PhyslibQuantumOptics.PhotonCHSH.bias s.B| +
        √2 * s.contrast ≤
      1
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.polarisation_local_iff`

Exact boundary for locality of every four-setting linear test on Φ⁺.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.polarisation_local_iff
  (s : PhyslibQuantumOptics.PhotonCHSH.Setup) :
  (∀ (A B : Bool → ℝ),
      (s.recorded
          (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus A
            B)).IsLocal) ↔
    |PhyslibQuantumOptics.PhotonCHSH.bias s.A * PhyslibQuantumOptics.PhotonCHSH.bias s.B| +
        √2 * s.contrast ≤
      1
```

### `PhyslibQuantumOptics.PhotonCHSH.Setup.clean_iff`

With perfect detection the visibility required for violation scales
inversely with the two independent routing contrasts.

```lean
theorem PhyslibQuantumOptics.PhotonCHSH.Setup.clean_iff (s : PhyslibQuantumOptics.PhotonCHSH.Setup)
  (ha : s.A.eff = 1) (hb : s.B.eff = 1) (h₁ : s.A.bg = 0) (h₂ : s.B.bg = 0) :
  (∃ A B,
      ¬(s.recorded
            (PhyslibQuantumOptics.PhotonCHSH.linear PhyslibQuantumOptics.PhotonCHSH.Kind.phiPlus A
              B)).IsLocal) ↔
    1 / √2 < s.v * (1 - 2 * s.e) * (1 - 2 * s.f)
```

Hypotheses:

- `ha : s.A.eff = 1`
- `hb : s.B.eff = 1`
- `h₁ : s.A.bg = 0`
- `h₂ : s.B.bg = 0`
