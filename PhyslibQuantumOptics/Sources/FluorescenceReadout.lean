/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibQuantumOptics.Sources.Fluorescence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The fluorescence dip with loss, background and finite timing resolution

## Overview

A splitter feeds two counters. For counter A, `ηA` is the probability that an
emitted photon reaches A and is detected there, and `bA` is the background rate.
There are four contributions to the pair density, according to which clicks
come from the atom. Dividing by the product of the singles gives a particularly
simple law. The contrast is multiplied by the product of the two signal fractions.

The nominal zero-delay measurement averages the correlation at true lags
`|t|`, with a probability law μ for the signed delay error. Its second moment
includes systematic offset. Neither Gaussian timing errors nor bounded support
are required.

## Key results

* `Counters.value_eq` reduces the four pair terms to one contrast.
* `Counters.readout_zero_iff` characterises a perfectly dark dip.
* `Counters.readout_bounds` bounds the dip from just the second moment.
* `example_readout` gives a worked example at drive equal to linewidth.

## Hypotheses

Use stationary photon-counting regression as in `Fluorescence`, independent
routing and loss for different photons, uncorrelated stationary backgrounds
in the two arms independent of the source, and a time-independent averaging
law. These are assumptions about first and second moments. There is no
dead time, saturation or cross-talk. The timing law describes the effective
pair response, including any bin width. It acts on the pair density and
leaves the constant singles unchanged.
-/

@[expose] public section

namespace PhyslibQuantumOptics.Fluorescence

open MeasureTheory Filter
noncomputable section

/-- Two counters fed by the same splitter. The two positive efficiencies
include routing, optical throughput and detection. -/
structure Counters where
  /-- Net single-photon detection probability in arm A. -/
  ηA : ℝ
  /-- Net single-photon detection probability in arm B. -/
  ηB : ℝ
  /-- Uncorrelated background rate in arm A. -/
  bA : ℝ
  /-- Uncorrelated background rate in arm B. -/
  bB : ℝ
  ηA_pos : 0 < ηA
  ηB_pos : 0 < ηB
  total_le : ηA + ηB ≤ 1
  bA_nonneg : 0 ≤ bA
  bB_nonneg : 0 ≤ bB

/-- Product of the signal fractions at emitted intensity `I`. -/
def Counters.contrast (D : Counters) (I : ℝ) : ℝ :=
  D.ηA * I / (D.ηA * I + D.bA) * (D.ηB * I / (D.ηB * I + D.bB))

/-- Normalised coincidence from an emitted intensity `I` and a normally
ordered pair density `J` at one delay. -/
def Counters.value (D : Counters) (I J : ℝ) : ℝ :=
  (D.ηA * D.ηB * J + D.ηA * I * D.bB + D.ηB * I * D.bA + D.bA * D.bB) /
    ((D.ηA * I + D.bA) * (D.ηB * I + D.bB))

/-- The reported zero-delay correlation, averaged with a signed timing law. -/
def Counters.readout (D : Counters) (Γ : ℝ) (ρ : State) (E : ℝ → State → State)
    (μ : Measure ℝ) : ℝ :=
  ∫ t, D.value (rate Γ ρ) (jump Γ (E |t| (jump Γ ρ))).trace.re ∂μ

variable {Γ Ω I : ℝ} {ρ : State} {E : ℝ → State → State} {μ : Measure ℝ}

namespace Counters

variable (D : Counters)

private lemma rates_pos (hI : 0 < I) :
    0 < D.ηA * I + D.bA ∧ 0 < D.ηB * I + D.bB :=
  ⟨add_pos_of_pos_of_nonneg (mul_pos D.ηA_pos hI) D.bA_nonneg,
   add_pos_of_pos_of_nonneg (mul_pos D.ηB_pos hI) D.bB_nonneg⟩

/-- Both arms retain some signal whenever the atom emits. -/
lemma contrast_pos (hI : 0 < I) : 0 < D.contrast I :=
  mul_pos (div_pos (mul_pos D.ηA_pos hI) (D.rates_pos hI).1)
    (div_pos (mul_pos D.ηB_pos hI) (D.rates_pos hI).2)

/-- Filtering and background cannot give contrast greater than one. -/
lemma contrast_le_one (hI : 0 < I) : D.contrast I ≤ 1 :=
  (mul_le_of_le_one_left (div_pos (mul_pos D.ηB_pos hI) (D.rates_pos hI).2).le
    ((div_le_one (D.rates_pos hI).1).mpr (le_add_of_nonneg_right D.bA_nonneg))).trans
    ((div_le_one (D.rates_pos hI).2).mpr (le_add_of_nonneg_right D.bB_nonneg))

/-- With positive signal, a background in either arm strictly reduces contrast. -/
theorem contrast_eq_one_iff (hI : 0 < I) :
    D.contrast I = 1 ↔ D.bA = 0 ∧ D.bB = 0 := by
  unfold contrast
  have ha := mul_pos D.ηA_pos hI
  have hb := mul_pos D.ηB_pos hI
  constructor
  · intro h
    rw [div_mul_div_comm, div_eq_iff (mul_pos (D.rates_pos hI).1 (D.rates_pos hI).2).ne'] at h
    have hA := D.bA_nonneg
    have hB := D.bB_nonneg
    have h1 := mul_nonneg ha.le hB
    have h2 := mul_nonneg hb.le hA
    have h3 := mul_nonneg hA hB
    constructor
    · apply le_antisymm _ hA
      exact nonpos_of_mul_nonpos_right (by linarith) hb
    · apply le_antisymm _ hB
      exact nonpos_of_mul_nonpos_right (by linarith) ha
  · rintro ⟨ha0, hb0⟩
    simp [ha0, hb0, ha.ne', hb.ne']

/-- The uncorrelated terms dilute the depth by the product of the two
signal fractions. The two efficiencies need not agree. -/
theorem value_eq (hI : 0 < I) (J : ℝ) :
    D.value I J = 1 - D.contrast I + D.contrast I * (J / I ^ 2) := by
  obtain ⟨ha, hb⟩ := D.rates_pos hI
  unfold value contrast
  field_simp
  ring

/-- Constant loss alone cancels for independent detections of distinct photons. -/
theorem value_loss_only (hI : 0 < I) (ha : D.bA = 0) (hb : D.bB = 0) (J : ℝ) :
    D.value I J = J / I ^ 2 := by
  rw [D.value_eq hI, (D.contrast_eq_one_iff hI).mpr ⟨ha, hb⟩]
  ring

end Counters

private lemma curve_nonneg (hΓ : 0 < Γ) (Ω t : ℝ) : 0 ≤ curve Γ Ω |t| :=
  (sq_nonneg _).trans (curve_lower hΓ Ω (abs_nonneg t))

private lemma integrable_curve [IsProbabilityMeasure μ] (hΓ : 0 < Γ) (Ω : ℝ) :
    Integrable (fun t => curve Γ Ω |t|) μ := by
  have hd : Differentiable ℝ (curve Γ Ω) := fun t => (curve_deriv Γ Ω t).differentiableAt
  apply (integrable_const (2 : ℝ)).mono_nonneg
    (hd.continuous.comp continuous_id.abs).aestronglyMeasurable (Eventually.of_forall (curve_nonneg hΓ Ω))
  refine Eventually.of_forall fun t => ?_
  change curve Γ Ω |t| ≤ 2
  have h := (abs_le.mp (curve_envelope hΓ Ω (abs_nonneg t))).1
  rw [show Real.exp (-(Γ * |t|)) = Real.exp (-(Γ / 2 * |t|)) ^ 2 by
    rw [sq, ← Real.exp_add]
    congr 1
    ring] at h
  linarith [sq_nonneg (1 - Real.exp (-(Γ / 2 * |t|)))]

variable [IsProbabilityMeasure μ]

/-- Timing errors act on the ideal correlation before background dilution. -/
theorem Counters.readout_eq (D : Counters) (hΓ : 0 < Γ) (hI : 0 < rate Γ ρ)
    (h : ∀ t, g2 Γ ρ E t = curve Γ Ω t) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    D.readout Γ ρ E μ =
      1 - D.contrast (rate Γ ρ) + D.contrast (rate Γ ρ) * ∫ t, curve Γ Ω |t| ∂μ := by
  have hJ (t : ℝ) :
      D.value (rate Γ ρ) (jump Γ (E |t| (jump Γ ρ))).trace.re =
        1 - D.contrast (rate Γ ρ) + D.contrast (rate Γ ρ) * curve Γ Ω |t| := by
    rw [D.value_eq hI, ← h |t|]
    rfl
  simp only [readout, hJ]
  rw [integral_add (integrable_const _) ((integrable_curve hΓ Ω).const_mul _),
    integral_const_mul]
  simp

/-- The dip remains exactly zero precisely with no background and no
timing displacement. Constant detection loss is immaterial. -/
theorem Counters.readout_zero_iff (D : Counters) (hΓ : 0 < Γ) (hI : 0 < rate Γ ρ)
    (h : ∀ t, g2 Γ ρ E t = curve Γ Ω t) :
    D.readout Γ ρ E μ = 0 ↔ D.bA = 0 ∧ D.bB = 0 ∧ ∀ᵐ t ∂μ, t = 0 := by
  rw [D.readout_eq hΓ hI h]
  have hc := D.contrast_pos hI
  have hle := D.contrast_le_one hI
  have hn : 0 ≤ fun t => curve Γ Ω |t| := curve_nonneg hΓ Ω
  have hz : (∫ t, curve Γ Ω |t| ∂μ) = 0 ↔ ∀ᵐ t ∂μ, t = 0 := by
    rw [integral_eq_zero_iff_of_nonneg hn (integrable_curve hΓ Ω)]
    constructor
    · intro hzero
      filter_upwards [hzero] with t ht
      by_contra ht'
      exact (curve_pos hΓ Ω (abs_pos.mpr ht')).ne' ht
    · intro hzero
      filter_upwards [hzero] with t ht
      simp [ht]
  constructor
  · intro he
    have hi := integral_nonneg (μ := μ) hn
    have h1 : D.contrast (rate Γ ρ) = 1 := by linarith [mul_nonneg hc.le hi]
    obtain ⟨ha, hb⟩ := (D.contrast_eq_one_iff hI).mp h1
    rw [h1] at he
    exact ⟨ha, hb, hz.mp (by linarith)⟩
  · rintro ⟨ha, hb, ht⟩
    rw [(D.contrast_eq_one_iff hI).mpr ⟨ha, hb⟩, hz.mpr ht]
    ring

/-- A bound using only the second moment of the signed delay error. -/
theorem Counters.readout_bounds (D : Counters) (hΓ : 0 < Γ) (hI : 0 < rate Γ ρ)
    (h : ∀ t, g2 Γ ρ E t = curve Γ Ω t)
    (hm : Integrable (fun t => t ^ 2) μ) :
    1 - D.contrast (rate Γ ρ) ≤ D.readout Γ ρ E μ ∧
    D.readout Γ ρ E μ ≤ 1 - D.contrast (rate Γ ρ) +
      D.contrast (rate Γ ρ) * ((Γ ^ 2 + 2 * Ω ^ 2) * (∫ t, t ^ 2 ∂μ) / 4) := by
  rw [D.readout_eq hΓ hI h]
  have hc := (D.contrast_pos hI).le
  constructor
  · exact le_add_of_nonneg_right
      (mul_nonneg hc (integral_nonneg (curve_nonneg hΓ Ω)))
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← integral_const_mul, ← integral_div]
    apply integral_mono (integrable_curve hΓ Ω) ((hm.const_mul _).div_const _)
    intro t
    simpa only [sq_abs] using curve_le_quadratic hΓ Ω (abs_nonneg t)

/-- Two arms with 40% net efficiency each and background rate 1/30
in units of the linewidth. -/
def exampleCounters : Counters :=
  ⟨2 / 5, 2 / 5, 1 / 30, 1 / 30, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- With Γ = Ω = 1, stationary intensity 1/3 and root mean square timing
error at most 1/5, the measured correlation is between 0.36 and 0.3792. -/
theorem example_readout (hI : rate 1 ρ = 1 / 3)
    (h : ∀ t, g2 1 ρ E t = curve 1 1 t)
    (hm : Integrable (fun t => t ^ 2) μ) (hb : (∫ t, t ^ 2 ∂μ) ≤ 1 / 25) :
    9 / 25 ≤ exampleCounters.readout 1 ρ E μ ∧
      exampleCounters.readout 1 ρ E μ ≤ 237 / 625 := by
  have hpos : 0 < rate 1 ρ := by rw [hI]; norm_num
  have hcontrast : exampleCounters.contrast (rate 1 ρ) = 16 / 25 := by
    rw [hI]
    norm_num [Counters.contrast, exampleCounters]
  obtain ⟨hl, hu⟩ := exampleCounters.readout_bounds zero_lt_one hpos h hm
  rw [hcontrast] at hl hu
  constructor <;> linarith

end
end PhyslibQuantumOptics.Fluorescence
