/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.PathBell

/-!
# Visibility, finite extinction and threshold counters

With probability 1 − v the source replaces the ideal pair by independent
fair bits. Each analyser can then misroute a photon with a fixed probability
e, the same for either input. Conditional on the ideal ports, these two
errors are independent. Finally, each designated output is measured by
a threshold counter with its own efficiency and background.

* `swap_kernel` realises symmetric wrong-port routing as a binary channel.
* `Setup.recorded_score` derives the signed CHSH score including all
  misses. The constant part comes from the two readout biases.
* `Setup.readout_iff` gives the Clauser–Horne test for each ideal score.
* `Setup.no_signal` gives a local control at zero visibility.

These are incoherent, setting-independent channels. They do not include
coherent phase errors. A designated click counts even on a multiple click.
-/

namespace PhyslibQuantumOptics.PhotonCHSH

open PhyslibQuantumMechanics Eberhard

noncomputable section

/-- Uniform marginals for either choice at each station. -/
def Fair (p : Law) : Prop := ∀ x y, p.alice x = 1 / 2 ∧ p.bob y = 1 / 2

/-- Each polarisation output alone is equiprobable for every Bell state. -/
theorem linear_fair (k : Kind) (A B : Bool → ℝ) : Fair (linear k A B) :=
  marginals k (fun x => pbs (A x)) (fun y => pbs (B y))

/-- A single path analyser gives a fair bit at every phase. -/
theorem path_fair (A B : Bool → ℝ) : Fair (path A B) :=
  marginals .phiPlus (fun x => interferometer (A x)) (fun y => interferometer (B y))

/-- With probability 1 − v, replace the pair by two independent fair bits. -/
def white (p : Law) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : Law where
  cell x y a b := v * p.cell x y a b + (1 - v) / 4
  nonneg x y a b := add_nonneg (mul_nonneg hv.1 (p.nonneg ..))
    (div_nonneg (sub_nonneg.mpr hv.2) (by norm_num))
  total x y := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.total]
    simp
    ring
  alice x := v * p.alice x + (1 - v) / 2
  bob y := v * p.bob y + (1 - v) / 2
  left x y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.left]
    simp
    ring
  right x y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.right]
    simp
    ring

/-- White replacement scales every signed CHSH combination by the retained fraction. -/
theorem white_score (p : Law) (x y : Bool) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Fine.score (white p v hv).cell x y = v * Fine.score p.cell x y := by
  simp only [Fine.score, Fine.corr, white]
  ring

/-- Uniform marginals survive white replacement. -/
theorem white_fair {p : Law} (h : Fair p) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Fair (white p v hv) := by
  intro x y
  simp only [white, (h x y).1, (h x y).2]
  constructor <;> ring

/-- A binary channel encoding an independent port swap. These are effective
channel parameters, distinct from the counter used after the splitter. -/
def swap (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) : Counter where
  eff := (1 - 2 * e) / (1 - e)
  bg := e
  eff_mem := by
    have h : 0 < 1 - e := by linarith [he.2]
    exact ⟨div_nonneg (by linarith [he.2]) h.le, (div_le_iff₀ h).mpr (by linarith [he.1])⟩
  bg_mem := ⟨he.1, by linarith [he.2]⟩

/-- Independent wrong-port routing multiplies a signed bit mean by 1 − 2e. -/
theorem swap_gain (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (swap e he).gain = 1 - 2 * e := by
  have h : 0 < 1 - e := by linarith [he.2]
  simp only [Counter.gain, swap]
  field_simp

/-- Each incident label reaches the opposite port with probability e. -/
theorem swap_kernel (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) (i a : Bool) :
    (swap e he).kernel i a = if i = a then 1 - e else e := by
  cases i <;> cases a <;> simp [Counter.kernel, Counter.response, swap_gain] <;>
    simp only [swap] <;> ring

/-- Imbalance of a counter on a fair incident bit. -/
def bias (A : Counter) := 1 - 2 * A.bg - A.gain

/-- On fair input bits the readout adds the product of the two counter biases. -/
theorem read_corr {p : Law} (hp : Fair p) (A B : Counter) (x y : Bool) :
    Fine.corr (p.read A B).cell x y =
      bias A * bias B + A.gain * B.gain * Fine.corr p.cell x y := by
  rw [Law.corr_eq, Law.read_joint, Law.corr_eq]
  simp only [Law.read, Counter.response, (hp x y).1, (hp x y).2, bias]
  ring

/-- The constant correlation term enters each signed CHSH combination twice. -/
theorem read_score {p : Law} (hp : Fair p) (A B : Counter) (x y : Bool) :
    Fine.score (p.read A B).cell x y =
      2 * bias A * bias B + A.gain * B.gain * Fine.score p.cell x y := by
  simp only [Fine.score, read_corr hp]
  ring

private theorem swap_fair {p : Law} (hp : Fair p) {e f : ℝ}
    (he : e ∈ Set.Icc (0 : ℝ) (1 / 2)) (hf : f ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Fair (p.read (swap e he) (swap f hf)) := by
  intro x y
  simp only [Law.read, Counter.response, (hp x y).1, (hp x y).2, swap_gain]
  simp only [swap]
  constructor <;> ring

/-- Visibility, two wrong-port probabilities and the actual counters. -/
structure Setup where
  /-- Fraction that retains the input law. -/
  v : ℝ
  /-- Alice's routing error. -/
  e : ℝ
  /-- Bob's routing error. -/
  f : ℝ
  hv : v ∈ Set.Icc (0 : ℝ) 1
  he : e ∈ Set.Icc (0 : ℝ) (1 / 2)
  hf : f ∈ Set.Icc (0 : ℝ) (1 / 2)
  /-- Alice's threshold counter. -/
  A : Counter
  /-- Bob's threshold counter. -/
  B : Counter

namespace Setup

variable (s : Setup)

/-- The full table of observed bits for each herald. -/
def recorded (p : Law) : Law :=
  ((white p s.v s.hv).read (swap s.e s.he) (swap s.f s.hf)).read s.A s.B

/-- Contrast remaining after all four local channels. -/
def contrast : ℝ := s.A.gain * s.B.gain * s.v * (1 - 2 * s.e) * (1 - 2 * s.f)

/-- Misrouting up to one half on either side leaves the contrast nonnegative. -/
theorem contrast_nonneg : 0 ≤ s.contrast := by
  have hg (D : Counter) : 0 ≤ D.gain := mul_nonneg (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hg _) (hg _)) s.hv.1)
    (by linarith [s.he.2])) (by linarith [s.hf.2])

/-- Affine transformation from the ideal score to the observed one. -/
def score (z : ℝ) : ℝ := 2 * bias s.A * bias s.B + s.contrast * z

/-- A larger ideal score cannot lower the recorded score in this model. -/
theorem monotone : Monotone s.score :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h s.contrast_nonneg) _

/-- Every signed facet with one negative term transforms by the same affine map. -/
theorem recorded_score {p : Law} (hp : Fair p) (x y : Bool) :
    Fine.score (s.recorded p).cell x y = s.score (Fine.score p.cell x y) := by
  have hw := white_fair hp s.v s.hv
  rw [recorded, read_score (swap_fair hw s.he s.hf), read_score hw, white_score]
  simp only [score, contrast, bias, swap_gain]
  simp only [swap]
  ring

/-- The recorded Clauser–Horne test is positive exactly when the transformed score exceeds two. -/
theorem readout_iff {p : Law} (hp : Fair p) :
    0 < (s.recorded p).ch ↔ 2 < s.score (Fine.score p.cell false false) := by
  rw [← recorded_score s hp false false, Law.score_eq]
  constructor <;> intro h <;> linarith

/-- The visibility-zero control is local after both stages of independent readout. -/
theorem no_signal (p : Law) (hv : s.v = 0) : (s.recorded p).IsLocal := by
  apply Law.read_local
  apply Law.read_local
  apply Law.local_of_independent
  intro x y
  simp [white, hv]
  norm_num

end Setup

end
end PhyslibQuantumOptics.PhotonCHSH
