/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Comb

/-!
# Origin of the carrier-envelope offset: group and phase velocity in the cavity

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
-/

open Complex Real

namespace PhyslibQuantumOptics

/-- A field with envelope `A` and carrier angular frequency `ωc`: `A t e^{i ωc t}`. -/
noncomputable def carrierField (ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * Complex.exp ((ωc * t : ℝ) * I)

/-- One round trip of length `L` in the first-order dispersion model: envelope delayed by
`L / vg`, carrier phase by `L / vp`. -/
noncomputable def propagate (L vg vp ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A (t - L / vg) * Complex.exp ((ωc * (t - L / vp) : ℝ) * I)

/-- Carrier-envelope phase slip per round trip, `Δφ = ωc L (1/vg - 1/vp)`. -/
noncomputable def roundTripSlip (L vg vp ωc : ℝ) : ℝ := ωc * L * (1 / vg - 1 / vp)

/-- Propagation is a delay by the group delay times the phase `e^{iΔφ}`. -/
theorem propagate_eq (L vg vp ωc : ℝ) (A : ℝ → ℂ) (t : ℝ) :
    propagate L vg vp ωc A t =
      Complex.exp (roundTripSlip L vg vp ωc * I) * carrierField ωc A (t - L / vg) := by
  simp only [propagate, carrierField, roundTripSlip]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The comb from the cavity.** In steady state the output is a pulse train with period
`L / vg` and phase step `Δφ = ωc L (1/vg - 1/vp)`. -/
theorem quasiPeriodic_of_steadyState {L vg vp ωc : ℝ} {A : ℝ → ℂ}
    (hss : ∀ t, carrierField ωc A t = propagate L vg vp ωc A t) :
    QuasiPeriodic (carrierField ωc A) (L / vg) (roundTripSlip L vg vp ωc) := fun t => by
  rw [hss, propagate_eq, add_sub_cancel_right]

/-- The offset frequency: `Δφ / (2π T) = f_c (1 - vg / vp)` with `ωc = 2π f_c`, `T = L / vg`. -/
theorem roundTripSlip_div {L vg vp fc : ℝ} (hL : L ≠ 0) (hg : vg ≠ 0) (hp : vp ≠ 0) :
    roundTripSlip L vg vp (2 * π * fc) / (2 * π * (L / vg)) = fc * (1 - vg / vp) := by
  simp only [roundTripSlip]
  have := Real.pi_pos.ne'
  field_simp

/-- In terms of the phase index `n = c / vp` and group index `ng = c / vg`:
`f_ceo = f_c (1 - n / ng)`. -/
theorem roundTripSlip_div_index {L c n ng fc : ℝ} (hL : L ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0)
    (hng : ng ≠ 0) :
    roundTripSlip L (c / ng) (c / n) (2 * π * fc) / (2 * π * (L / (c / ng))) =
      fc * (1 - n / ng) := by
  rw [roundTripSlip_div hL (div_ne_zero hc hng) (div_ne_zero hc hn)]
  field_simp

end PhyslibQuantumOptics
