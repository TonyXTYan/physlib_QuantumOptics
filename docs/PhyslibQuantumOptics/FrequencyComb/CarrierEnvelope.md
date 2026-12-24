# Origin of the carrier-envelope offset: group and phase velocity in the cavity

Module `PhyslibQuantumOptics.FrequencyComb.CarrierEnvelope`, source [`PhyslibQuantumOptics/FrequencyComb/CarrierEnvelope.lean`](../../../PhyslibQuantumOptics/FrequencyComb/CarrierEnvelope.lean).

## Model (assumptions, all explicit)

* **Envelope and carrier.** The intracavity field at a fixed plane is `A(t) e^{i ω_c t}` with a
  complex envelope `A` and a carrier angular frequency `ω_c = 2π f_c`.
* **First-order dispersion.** One round trip of length `L` delays the envelope by the group delay
  `L / v_g` and the carrier phase by the phase delay `L / v_p`, and does nothing else:
  `propagate L v_g v_p ω_c A t = A(t - L/v_g) e^{i ω_c (t - L/v_p)}`. Higher-order dispersion,
  gain, loss and nonlinearity (which reshape the envelope) are left out. This model is the
  hypothesis; it is not derived from Maxwell's equations here.
* **Steady state.** The field leaving the output coupler now is the field that left it one round
  trip ago, propagated once round the cavity: `A t e^{i ω_c t} = propagate … A t` for all `t`.

## Results

* `propagate_eq` : propagation is a delay by `T = L / v_g` times the phase
  `e^{iΔφ}`, `Δφ = ω_c L (1/v_g - 1/v_p)` (`roundTripSlip`).
* `quasiPeriodic_of_steadyState` : in steady state the output is a pulse train with period
  `T = L / v_g` and carrier-envelope phase step `Δφ`.
* `roundTripSlip_div` : the offset `f_ceo = Δφ / (2π T) = f_c (1 - v_g / v_p)`.
* `roundTripSlip_div_index` : with indices `n = c/v_p`, `n_g = c/v_g`,
  `f_ceo = f_c (1 - n / n_g)`.
  Since `Δφ` is defined modulo `2π`, `f_ceo` is defined modulo `f_rep = v_g / L`
  (`range_combLine_add_mul` in `Comb.lean`).

All results are fully proved (no `sorry`, no extra axioms).

### `PhyslibQuantumOptics.carrierField`

A field with envelope `A` and carrier angular frequency `ωc`: `A t e^{i ωc t}`.

```lean
def PhyslibQuantumOptics.carrierField (ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def carrierField (ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * Complex.exp ((ωc * t : ℝ) * I)
```

### `PhyslibQuantumOptics.propagate`

One round trip of length `L` in the first-order dispersion model: envelope delayed by
`L / vg`, carrier phase by `L / vp`.

```lean
def PhyslibQuantumOptics.propagate (L vg vp ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def propagate (L vg vp ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A (t - L / vg) * Complex.exp ((ωc * (t - L / vp) : ℝ) * I)
```

### `PhyslibQuantumOptics.roundTripSlip`

Carrier-envelope phase slip per round trip, `Δφ = ωc L (1/vg - 1/vp)`.

```lean
def PhyslibQuantumOptics.roundTripSlip (L vg vp ωc : ℝ) : ℝ
```

Definition:

```lean
noncomputable def roundTripSlip (L vg vp ωc : ℝ) : ℝ := ωc * L * (1 / vg - 1 / vp)
```

### `PhyslibQuantumOptics.propagate_eq`

Propagation is a delay by the group delay times the phase `e^{iΔφ}`.

```lean
theorem PhyslibQuantumOptics.propagate_eq (L vg vp ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) :
  PhyslibQuantumOptics.propagate L vg vp ωc A t =
    Complex.exp (↑(PhyslibQuantumOptics.roundTripSlip L vg vp ωc) * Complex.I) *
      PhyslibQuantumOptics.carrierField ωc A (t - L / vg)
```

### `PhyslibQuantumOptics.quasiPeriodic_of_steadyState`

**The comb from the cavity.** In steady state the output is a pulse train with period
`L / vg` and phase step `Δφ = ωc L (1/vg - 1/vp)`.

```lean
theorem PhyslibQuantumOptics.quasiPeriodic_of_steadyState {L vg vp ωc : ℝ} {A : ℝ → ℂ}
  (hss :
    ∀ (t : ℝ),
      PhyslibQuantumOptics.carrierField ωc A t = PhyslibQuantumOptics.propagate L vg vp ωc A t) :
  PhyslibQuantumOptics.QuasiPeriodic (PhyslibQuantumOptics.carrierField ωc A) (L / vg)
    (PhyslibQuantumOptics.roundTripSlip L vg vp ωc)
```

Hypotheses:

- `hss : ∀ (t : ℝ), PhyslibQuantumOptics.carrierField ωc A t = PhyslibQuantumOptics.propagate L vg vp ωc A t`

### `PhyslibQuantumOptics.roundTripSlip_div`

The offset frequency: `Δφ / (2π T) = f_c (1 - vg / vp)` with `ωc = 2π f_c`, `T = L / vg`.

```lean
theorem PhyslibQuantumOptics.roundTripSlip_div {L vg vp fc : ℝ} (hL : L ≠ 0) (hg : vg ≠ 0) (hp : vp ≠ 0) :
  PhyslibQuantumOptics.roundTripSlip L vg vp (2 * Real.pi * fc) / (2 * Real.pi * (L / vg)) =
    fc * (1 - vg / vp)
```

Hypotheses:

- `hL : L ≠ 0`
- `hg : vg ≠ 0`
- `hp : vp ≠ 0`

### `PhyslibQuantumOptics.roundTripSlip_div_index`

In terms of the phase index `n = c / vp` and group index `ng = c / vg`:
`f_ceo = f_c (1 - n / ng)`.

```lean
theorem PhyslibQuantumOptics.roundTripSlip_div_index {L c n ng fc : ℝ} (hL : L ≠ 0) (hc : c ≠ 0)
  (hn : n ≠ 0) (hng : ng ≠ 0) :
  PhyslibQuantumOptics.roundTripSlip L (c / ng) (c / n) (2 * Real.pi * fc) /
      (2 * Real.pi * (L / (c / ng))) =
    fc * (1 - n / ng)
```

Hypotheses:

- `hL : L ≠ 0`
- `hc : c ≠ 0`
- `hn : n ≠ 0`
- `hng : ng ≠ 0`
