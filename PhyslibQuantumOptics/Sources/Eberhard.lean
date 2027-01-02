/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.BellReadout
import PhyslibQuantumOptics.Sources.BellPhotons

/-!
# The Eberhard efficiency boundary with two unequal detectors

Prepare one photon per arm in the state proportional to r |00⟩ + |11⟩.
The first setting on both arms measures the two input ports. The second
projects onto the directions (1, √r) and (1, −√r). The two positive
amplitudes cancel at the fourth setting pair.

* `source_ch` gives the exact all-trial expression with losses and
  independent background on the two arms.
* `asymmetric_iff` gives the sharp condition 3uv > u + v for some
  member of this family to violate Clauser–Horne without background.
  The complementary bound `Law.no_violation` covers all binary
  no-signalling inputs.
* `symmetric_iff` specialises the condition to η > 2/3. The limit is
  approached by weakly entangled pairs. A product state at r = 0
  gives no positive excess.
* `example_win` and `low_efficiency_win` give explicit uniform-setting
  game probabilities with unequal losses and nonzero background.

The optical input is a pure state, the analysers are lossless, and every
heralded trial supplies the designated bits. The two detector channels
act independently of one another and of the settings.
-/

namespace PhyslibQuantumOptics.Eberhard

open PhyslibQuantumMechanics.Bell Complex Matrix

noncomputable section

/-- The positive output projects onto the direction (1,t). The negative
output projects onto the orthogonal direction (−t,1). -/
def analyser (t : ℝ) : BeamSplitter :=
  ⟨⟨(Real.sqrt (1 + t ^ 2) : ℂ)⁻¹ • !![1, (t : ℂ); -(t : ℂ), 1], by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (show Real.sqrt (1 + t ^ 2) ≠ 0 by positivity)
    have hq : (Real.sqrt (1 + t ^ 2) : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply] <;> field_simp <;> ring_nf <;> simp [hq]⟩⟩

/-- A normalised superposition of two ways to put the photons into
corresponding input ports. -/
def state (r : ℝ) : PairState := fun ij =>
  if ij.1 = ij.2 then
    ((if ij.1 = 0 then (r : ℝ) else 1) / Real.sqrt (1 + r ^ 2) : ℝ)
  else 0

/-- The two squared input amplitudes add to one. -/
theorem state_total (r : ℝ) : ∑ ij, normSq (state r ij) = 1 := by
  have h : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  simp [state, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_ofReal,
    -Complex.ofReal_div]
  field_simp
  linarith

/-- The pair cannot be written as a product of two one-photon states
at any positive r. -/
theorem entangled {r : ℝ} (hr : 0 < r) :
    ¬ ∃ f g : Fin 2 → ℂ, ∀ i j, state r (i, j) = f i * g j := by
  rintro ⟨f, g, h⟩
  have he : state r (0, 0) * state r (1, 1) = state r (0, 1) * state r (1, 0) := by
    simp only [h]
    ring
  have hs : (Real.sqrt (1 + r ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt (1 + r ^ 2) ≠ 0 by positivity)
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [state, hs, hn] at he

/-- Positive coincidence probability for arbitrary real analyser slopes. -/
theorem coincidence_eq (r t u : ℝ) :
    outProb (analyser t).U (analyser u).U (state r) 0 0 =
      (r + t * u) ^ 2 / ((1 + r ^ 2) * (1 + t ^ 2) * (1 + u ^ 2)) := by
  open scoped Kronecker in
  have ha : ((((analyser t).U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      ((analyser u).U : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ state r) (0, 0) =
      (((r + t * u) / (Real.sqrt (1 + r ^ 2) * Real.sqrt (1 + t ^ 2) *
        Real.sqrt (1 + u ^ 2)) : ℝ) : ℂ) := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, state, analyser, div_eq_mul_inv]
    ring
  unfold outProb
  rw [ha, Complex.normSq_ofReal, ← sq, div_pow, mul_pow, mul_pow]
  simp only [Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]

/-- Input ratio r with analyser slopes 0, √r and 0, −√r. -/
def source (r : ℝ) : Law :=
  photons (state r) (state_total r)
    (fun x => analyser (if x then Real.sqrt r else 0))
    (fun y => analyser (if y then -Real.sqrt r else 0))

/-- Probability of the weaker input branch for 0 < r < 1. -/
def share (r : ℝ) : ℝ := r ^ 2 / (1 + r ^ 2)

/-- The first analyser on each side directly observes the input labels. -/
theorem singles (r : ℝ) :
    (source r).alice false = share r ∧ (source r).bob false = share r := by
  have hs : 0 ≤ 1 + r ^ 2 := by positivity
  simp [source, photons, first, second, mulVec, dotProduct, Fin.sum_univ_two, analyser, state,
    Complex.normSq_ofReal, -Complex.ofReal_div, share, ← sq, div_pow, Real.sq_sqrt hs]

/-- The marginal is biased, excluding maximal entanglement when
the Schmidt amplitudes are unequal. -/
theorem biased {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    (source r).alice false < 1 / 2 := by
  rw [(singles r).1, share, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The fourth coincidence vanishes by destructive interference. -/
theorem coincidences {r : ℝ} (hr : 0 ≤ r) :
    (source r).cell false false true true = share r ∧
    (source r).cell false true true true = share r / (1 + r) ∧
    (source r).cell true false true true = share r / (1 + r) ∧
    (source r).cell true true true true = 0 := by
  simp [source, photons, port, coincidence_eq, share, Real.sq_sqrt hr, Real.mul_self_sqrt hr]
  field_simp

/-- Closed expression for loss without background. -/
theorem source_loss {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
    (source r).loss u v =
      share r * (u * v * (1 + 2 / (1 + r)) - u - v) := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := coincidences hr
  rw [Law.loss, Law.pairs, (singles r).1, (singles r).2, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

/-- The complete Clauser–Horne prediction with unequal detector efficiencies
and independent backgrounds. -/
theorem source_ch {r : ℝ} (hr : 0 ≤ r) (A B : Counter) :
    ((source r).read A B).ch =
      (1 - A.bg) * (1 - B.bg) *
        (share r * (A.eff * B.eff * (1 + 2 / (1 + r)) - A.eff - B.eff)) -
      A.bg * (1 - B.bg) * (1 - B.eff * share r) -
      (1 - A.bg) * B.bg * (1 - A.eff * share r) := by
  rw [Law.read_ch, source_loss hr, (singles r).1, (singles r).2]

/-- A product state at r = 0 has zero excess without background. -/
theorem product_zero (u v : ℝ) : (source 0).loss u v = 0 := by
  rw [source_loss le_rfl]
  simp [share]

/-- At r = 0 the source is local even with arbitrary independent
detector channels. This gives a concrete instance of the local null. -/
theorem product_local (A B : Counter) : ((source 0).read A B).IsLocal := by
  apply Law.read_local
  apply Law.local_of_independent
  intro x y
  cases x <;> cases y <;>
    norm_num [source, photons, first, second, analyser, outProb, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, state, port]

/-- There is no violation at the efficiency boundary by any member
of this family. Above the boundary, choose a small positive input ratio. -/
theorem asymmetric_iff {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ 0 < ((source r).read (.clean u hu) (.clean v hv)).ch) ↔
      u + v < 3 * u * v := by
  constructor
  · rintro ⟨r, _, _, h⟩
    by_contra! hf
    exact h.not_ge ((source r).no_violation (.clean u hu) (.clean v hv) hf)
  · intro h
    let r := (3 * u * v - u - v) / 4
    have huv : u * v ≤ 1 := (mul_le_of_le_one_right hu.1 hv.2).trans hu.2
    have hr : 0 < r := by unfold r; linarith
    have hs : r < 1 := by unfold r; linarith [hu.1, hv.1]
    refine ⟨r, hr, hs, ?_⟩
    rw [Law.clean_ch, source_loss hr.le]
    refine mul_pos (by unfold share; positivity) ?_
    have he : 3 * u * v - u - v = 4 * r := by unfold r; ring
    have h₁ := mul_le_of_le_one_right hr.le huv
    have h₂ := mul_pos hr (show 0 < 1 + r by positivity)
    field_simp
    nlinarith [congrArg (fun x => x * (1 + r)) he]

/-- A perfect partner reduces the other station's lower limit to
one half when neither detector has a background. -/
theorem perfect_partner_iff {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧
      0 < ((source r).read (.clean η hη) (.clean 1 (by simp))).ch) ↔ 1 / 2 < η := by
  rw [asymmetric_iff hη]
  constructor <;> intro h <;> linarith

/-- With identical efficiencies, two thirds is the sharp lower limit for
violating the inequality in the absence of background. -/
theorem symmetric_iff {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ 0 < ((source r).read (.clean η hη) (.clean η hη)).ch) ↔
      2 / 3 < η := by
  rw [asymmetric_iff hη hη]
  constructor
  · intro h
    by_contra! hh
    nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hh)]
  · intro h
    nlinarith [mul_pos (show 0 < η by linarith) (sub_pos.mpr h)]

/-- Critical common efficiency for a positive input ratio. -/
def critical (r : ℝ) : ℝ := 2 * (1 + r) / (3 + r)

/-- Exact critical efficiency at a fixed ratio. The two arms have the
same efficiency and zero background. -/
theorem critical_iff {r η : ℝ} (hr : 0 < r) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 < ((source r).read (.clean η hη) (.clean η hη)).ch ↔ critical r < η := by
  rw [Law.clean_ch, source_loss hr.le, mul_pos_iff_of_pos_left (by unfold share; positivity)]
  have e : η * η * (1 + 2 / (1 + r)) - η - η =
      η * ((3 + r) * η - 2 * (1 + r)) / (1 + r) := by
    field_simp
    ring
  rw [e, critical, lt_div_iff₀ (by positivity), zero_mul, div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    have hpos := pos_of_mul_pos_right h hη.1
    linarith
  · intro h
    exact mul_pos (pos_of_mul_pos_left (by linarith : 0 < η * (3 + r)) (by positivity))
      (by linarith)

/-- At every positive ratio the threshold is strictly above two thirds. -/
theorem critical_gt {r : ℝ} (hr : 0 < r) : 2 / 3 < critical r := by
  rw [critical, lt_div_iff₀ (by positivity)]
  linarith

open Filter Topology in
/-- The threshold converges to two thirds as r decreases to zero. -/
theorem critical_limit : Tendsto critical (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have h : ContinuousAt critical 0 := by unfold critical; fun_prop (disch := norm_num)
  simpa [critical] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto

open Filter Topology in
/-- As the threshold tends to two thirds the ideal signal vanishes.
The limiting score retains the penalty for background on just one arm. -/
theorem background_limit (A B : Counter) :
    Tendsto (fun r => ((source r).read A B).ch) (𝓝[>] 0)
      (𝓝 (-A.bg * (1 - B.bg) - (1 - A.bg) * B.bg)) := by
  let f := fun r : ℝ =>
    (1 - A.bg) * (1 - B.bg) *
      (share r * (A.eff * B.eff * (1 + 2 / (1 + r)) - A.eff - B.eff)) -
    A.bg * (1 - B.bg) * (1 - B.eff * share r) -
    (1 - A.bg) * B.bg * (1 - A.eff * share r)
  have hf : ContinuousAt f 0 := by unfold f share; fun_prop (disch := norm_num)
  have he : f 0 = -A.bg * (1 - B.bg) - (1 - A.bg) * B.bg := by simp [f, share]
  rw [← he]
  apply (hf.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (source_ch (show (0 : ℝ) < r from hr).le A B).symm

/-- One pair with ratio 1/3, efficiencies 95% and 90%, and independent
per-gate background probabilities 1/10000 and 1/5000. -/
def exampleLaw : Law :=
  (source (1 / 3)).read
    ⟨0.95, 1 / 10000, by norm_num, by norm_num⟩
    ⟨0.90, 1 / 5000, by norm_num, by norm_num⟩

/-- Exact uniform-setting win probability of the example. -/
theorem example_exact : exampleLaw.winProb = 2445551059 / 3200000000 := by
  rw [exampleLaw, Law.winProb_eq, source_ch (by norm_num)]
  norm_num [share]

/-- A convenient lower bound for finite-sample designs. -/
theorem example_win : 0.764 < exampleLaw.winProb := by
  rw [example_exact]
  norm_num

/-- The complete example table has no setting-independent local model. -/
theorem example_nonlocal : ¬exampleLaw.IsLocal := by
  intro h
  linarith [exampleLaw.local_win h, example_win]

/-- Both efficiencies can be below 81% even with nonzero background.
Here r = 1/5, the efficiencies are 80% and 75%, and the background
probabilities are 1/10000 and 1/5000. -/
theorem low_efficiency_win :
    let A : Counter := ⟨0.80, 1 / 10000, by norm_num, by norm_num⟩
    let B : Counter := ⟨0.75, 1 / 5000, by norm_num, by norm_num⟩
    0.7508 < ((source (1 / 5)).read A B).winProb := by
  dsimp only
  rw [Law.winProb_eq, source_ch (by norm_num)]
  norm_num [share]

end
end PhyslibQuantumOptics.Eberhard
