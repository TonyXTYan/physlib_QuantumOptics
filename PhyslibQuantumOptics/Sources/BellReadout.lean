/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ClauserHorne

/-!
# Two unequal threshold counters with background

A designated photon survives with probability η. Independently there is
at least one background count with probability d. A positive bit means
at least one of these events occurs. Applying the two binary channels
independently gives the entire reported law, including the double miss.

* `Law.read_ch` separates the background-free Clauser–Horne expression
  from the cost of accidental counts. It permits different efficiencies
  and backgrounds on the two arms.
* `Law.no_violation` excludes a positive result for every binary
  no-signalling input when 3ηAηB ≤ ηA + ηB. This includes equal
  efficiencies at or below two thirds.
* `Law.read_local` shows that these independent channels preserve
  locality even when their efficiencies and backgrounds differ.

The model describes at most one signal photon per arm and an arbitrary
number of independent background counts per gate through the probability
of any such counts. It assumes the same parameters at both settings of
each station. Loss can include a failure to register a photon in the gate.
-/

namespace PhyslibQuantumOptics.Eberhard

open MeasureTheory

noncomputable section

/-- Efficiency for an incident designated photon and probability of
at least one unrelated count during the gate. -/
structure Counter where
  /-- Efficiency. -/
  eff : ℝ
  /-- Background probability. -/
  bg : ℝ
  /-- The efficiency is a probability. -/
  eff_mem : eff ∈ Set.Icc (0 : ℝ) 1
  /-- The background is a probability. -/
  bg_mem : bg ∈ Set.Icc (0 : ℝ) 1

namespace Counter

/-- A detector with no background. -/
def clean (η : ℝ) (h : η ∈ Set.Icc (0 : ℝ) 1) : Counter :=
  ⟨η, 0, h, by simp⟩

variable (D : Counter)

/-- Extra click probability attributable to the signal. -/
def gain : ℝ := (1 - D.bg) * D.eff

/-- Output click probability given a signal probability p.
Only a signal in a background-free gate can add a positive bit. -/
def response (p : ℝ) : ℝ := D.bg + D.gain * p

/-- The response is a probability at every admissible input. -/
theorem response_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    D.response p ∈ Set.Icc (0 : ℝ) 1 := by
  have hg : 0 ≤ D.gain := mul_nonneg (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.1
  have hu : D.gain ≤ 1 - D.bg :=
    mul_le_of_le_one_right (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.2
  exact ⟨add_nonneg D.bg_mem.1 (mul_nonneg hg hp.1),
    by unfold response; linarith [mul_le_of_le_one_right hg hp.2]⟩

/-- Conditional probability of the observed bit given the ideal bit. -/
def kernel (i a : Bool) : ℝ :=
  let q := D.response (if i then 1 else 0)
  if a then q else 1 - q

/-- Both outcomes have nonnegative probability. -/
theorem nonneg (i a : Bool) : 0 ≤ D.kernel i a := by
  have h := D.response_mem (p := if i then 1 else 0) (by cases i <;> simp)
  cases a
  · exact sub_nonneg.mpr h.2
  · exact h.1

/-- The channel retains every trial. -/
theorem total (i : Bool) : ∑ a, D.kernel i a = 1 := by
  simp [kernel]

/-- Average response on a normalised input mass function. -/
theorem average (w : Bool → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, w i * D.kernel i true = D.response (w true) := by
  simp [kernel, response]
  simp only [Fintype.sum_bool] at hw
  linear_combination D.bg * hw

end Counter

namespace Law

variable (p : Law) (A B : Counter)

/-- Two independent local detector channels acting on one trial. -/
def observed (x y a b : Bool) : ℝ :=
  ∑ i, ∑ j, p.cell x y i j * A.kernel i a * B.kernel j b

private theorem sum_b (x y a : Bool) :
    ∑ b, p.observed A B x y a b = ∑ i, (∑ j, p.cell x y i j) * A.kernel i a := by
  unfold observed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  simp only [← Finset.mul_sum, Counter.total, mul_one]

private theorem sum_a (x y b : Bool) :
    ∑ a, p.observed A B x y a b = ∑ j, (∑ i, p.cell x y i j) * B.kernel j b := by
  unfold observed
  rw [Finset.sum_comm]
  conv_rhs => simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Counter.total, mul_one]

/-- The measured table is normalised, nonnegative and has local
marginals given by the two single-counter responses. -/
def read : Law where
  cell := p.observed A B
  nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (p.nonneg ..) (A.nonneg ..)) (B.nonneg ..)
  total x y := by
    simp_rw [p.sum_b]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Counter.total, mul_one, p.total]
  alice x := A.response (p.alice x)
  bob y := B.response (p.bob y)
  left x y := by
    rw [p.sum_b, A.average _ (p.total x y), p.left]
  right x y := by
    rw [p.sum_a, B.average _ (by rw [Finset.sum_comm, p.total]), p.right]

/-- A reported coincidence can originate in the background on both
sides, a signal on one side, or signals on both. -/
theorem read_joint (x y : Bool) :
    (p.read A B).cell x y true true = A.bg * B.bg +
      A.gain * B.bg * p.alice x + A.bg * B.gain * p.bob y +
      A.gain * B.gain * p.cell x y true true := by
  change p.observed A B x y true true = _
  rw [← p.left x y, ← p.right x y]
  have ht := p.total x y
  simp only [Fintype.sum_bool] at ht
  simp [observed, Counter.kernel, Counter.response]
  linear_combination A.bg * B.bg * ht

/-- Clauser–Horne with loss alone at efficiencies u and v. -/
def loss (u v : ℝ) : ℝ := u * v * p.pairs - u * p.alice false - v * p.bob false

/-- Independent background clicks mix the loss-only score with the two
nonpositive scores of an always-clicking station. If both stations always
click the score is zero. -/
theorem read_ch :
    (p.read A B).ch =
      (1 - A.bg) * (1 - B.bg) * p.loss A.eff B.eff -
      A.bg * (1 - B.bg) * (1 - B.eff * p.bob false) -
      (1 - A.bg) * B.bg * (1 - A.eff * p.alice false) := by
  have hA : (p.read A B).alice false = A.response (p.alice false) := rfl
  have hB : (p.read A B).bob false = B.response (p.bob false) := rfl
  simp only [ch, loss, pairs, read_joint, hA, hB, Counter.response, Counter.gain]
  ring

/-- In the absence of background the pair terms lose both efficiencies
and the single terms lose only the efficiency of their own detector. -/
theorem clean_ch {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (p.read (.clean u hu) (.clean v hv)).ch = p.loss u v := by
  simp [read_ch, Counter.clean]

/-- Each positive coincidence is bounded by a corresponding single rate. -/
theorem pairs_upper :
    p.pairs ≤ min (p.alice false) (p.bob false) + p.alice false + p.bob false := by
  have ha (x y) : p.cell x y true true ≤ p.alice x := by
    rw [← p.left x y, Fintype.sum_bool]
    linarith [p.nonneg x y true false]
  have hb (x y) : p.cell x y true true ≤ p.bob y := by
    rw [← p.right x y, Fintype.sum_bool]
    linarith [p.nonneg x y false true]
  unfold pairs
  linarith [le_min (ha false false) (hb false false), ha false true,
    hb true false, p.nonneg true true true true]

/-- An exact budget for unequal backgrounds. Each background odds
ratio is weighted by the probability of no detected signal on the
opposite arm. A detector that always fires is excluded here. -/
theorem background_iff (ha : A.bg < 1) (hb : B.bg < 1) :
    0 < (p.read A B).ch ↔
      A.bg / (1 - A.bg) * (1 - B.eff * p.bob false) +
      B.bg / (1 - B.bg) * (1 - A.eff * p.alice false) < p.loss A.eff B.eff := by
  have hA : 0 < 1 - A.bg := sub_pos.mpr ha
  have hB : 0 < 1 - B.bg := sub_pos.mpr hb
  rw [read_ch]
  field_simp
  constructor <;> intro h <;> linarith

/-- An asymmetric efficiency bound valid for every binary no-signalling source. -/
theorem loss_upper {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    p.loss u v ≤ (3 * u * v - u - v) * min (p.alice false) (p.bob false) := by
  have h := mul_le_mul_of_nonneg_left p.pairs_upper (mul_nonneg hu.1 hv.1)
  have ha := mul_le_mul_of_nonneg_left (min_le_left (p.alice false) (p.bob false))
    (mul_nonneg hu.1 (sub_nonneg.mpr hv.2))
  have hb := mul_le_mul_of_nonneg_left (min_le_right (p.alice false) (p.bob false))
    (mul_nonneg hv.1 (sub_nonneg.mpr hu.2))
  unfold loss
  linarith

/-- The two background terms in the reported score can only subtract
from the no-background term multiplied by the quiet fraction. -/
theorem read_upper :
    (p.read A B).ch ≤ (1 - A.bg) * (1 - B.bg) * p.loss A.eff B.eff := by
  have ha := (mul_le_of_le_one_right A.eff_mem.1 (p.alice_mem false).2).trans A.eff_mem.2
  have hb := (mul_le_of_le_one_right B.eff_mem.1 (p.bob_mem false).2).trans B.eff_mem.2
  rw [read_ch]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr A.bg_mem.2) B.bg_mem.1)
    (sub_nonneg.mpr ha))).trans (sub_le_self _ (mul_nonneg
      (mul_nonneg A.bg_mem.1 (sub_nonneg.mpr B.bg_mem.2)) (sub_nonneg.mpr hb)))

/-- No binary no-signalling input violates this inequality at or below
the efficiency boundary, even with independent background. -/
theorem no_violation (h : 3 * A.eff * B.eff ≤ A.eff + B.eff) :
    (p.read A B).ch ≤ 0 := by
  apply (p.read_upper A B).trans
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr A.bg_mem.2) (sub_nonneg.mpr B.bg_mem.2)) ?_
  apply (p.loss_upper A.eff_mem B.eff_mem).trans
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (le_min (p.alice_mem false).1 (p.bob_mem false).1)

private theorem expected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Counter) {f : Ω → ℝ} (hf : Integrable f μ) :
    D.response (∫ ω, f ω ∂μ) = ∫ ω, D.response (f ω) ∂μ := by
  unfold Counter.response
  rw [integral_add (integrable_const _) (hf.const_mul _), integral_const_mul]
  simp

private theorem expected_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    A.bg * B.bg + A.gain * B.bg * (∫ ω, f ω ∂μ) + A.bg * B.gain * (∫ ω, g ω ∂μ) +
      A.gain * B.gain * (∫ ω, f ω * g ω ∂μ) =
    ∫ ω, A.response (f ω) * B.response (g ω) ∂μ := by
  have h₀ : Integrable (fun _ : Ω => A.bg * B.bg) μ := integrable_const _
  have h₁ := hf.const_mul (A.gain * B.bg)
  have h₂ := hg.const_mul (A.bg * B.gain)
  have h₃ := hfg.const_mul (A.gain * B.gain)
  rw [← integral_const_mul, ← integral_const_mul (A.bg * B.gain),
    ← integral_const_mul (A.gain * B.gain),
    show A.bg * B.bg = ∫ _ : Ω, A.bg * B.bg ∂μ by simp,
    ← integral_add' h₀ h₁, ← integral_add' (h₀.add h₁) h₂,
    ← integral_add' ((h₀.add h₁).add h₂) h₃]
  refine integral_congr_ae (ae_of_all μ fun ω => ?_)
  simp only [Pi.add_apply, Counter.response]
  ring

/-- Independent local readout preserves a common hidden-state model.
The conclusion also covers imperfect efficiency and spurious clicks. -/
theorem read_local (h : p.IsLocal) : (p.read A B).IsLocal := by
  obtain ⟨Ω, m, μ, hμ, f, g, mf, mg, hf, hg, sf, sg, sp⟩ := h
  refine ⟨Ω, m, μ, hμ, fun x ω => A.response (f x ω), fun y ω => B.response (g y ω),
    fun x => aestronglyMeasurable_const.add ((mf x).const_mul _),
    fun y => aestronglyMeasurable_const.add ((mg y).const_mul _),
    fun x ω => A.response_mem (hf x ω), fun y ω => B.response_mem (hg y ω), ?_, ?_, ?_⟩
  · intro x
    change A.response (p.alice x) = _
    rw [sf, expected A (integrable_response (mf x) (hf x))]
  · intro y
    change B.response (p.bob y) = _
    rw [sg, expected B (integrable_response (mg y) (hg y))]
  · intro x y
    rw [read_joint, sf, sg, sp]
    refine expected_pair A B (integrable_response (mf x) (hf x))
      (integrable_response (mg y) (hg y)) ?_
    refine integrable_response ((mf x).mul (mg y)) fun ω => ?_
    exact ⟨mul_nonneg (hf x ω).1 (hg y ω).1,
      (mul_le_of_le_one_right (hf x ω).1 (hg y ω).2).trans (hf x ω).2⟩

end Law

end
end PhyslibQuantumOptics.Eberhard
