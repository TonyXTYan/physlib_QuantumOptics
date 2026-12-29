/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.RemoteHerald
import PhyslibQuantumMechanics.Nonlocality.IonBell

/-!
# Remote CHSH with an optical herald and two atomic readouts

After the central flag, both endpoints choose equatorial spin bases.
The two local fluorescence channels act independently on the latent
spin outcomes. Every flagged trial contributes, even on two misses.

* `Setup.from_herald` derives the recorded bits from the optical
  projection and both local channels.
* `Setup.local_iff` tests all eight inequalities for the chosen settings.
  `Setup.optimal` concerns equatorial analysers only.
* `design_win`, `design_fidelity` and `design_success` distinguish the
  game conditional on a flag, the state fidelity and the rate per attempt.

Before-choice flagging is a protocol assumption. The probability model
does not certify timing or independent setting choices in an experiment.
-/

namespace PhyslibQuantumOptics.Remote

open PhyslibQuantumMechanics AtomicBell Real

noncomputable section

namespace Setup

variable (S : Setup) (A B : Readout)

/-- Atomic decisions on the heralded ensemble, including accidental flags. -/
def table : Fine.Table :=
  recorded A B (fun x y => S.visibility * cos (Circuit.alice x + -Circuit.bob y))

/-- Both response matrices act on the entire conditional table. -/
theorem from_herald {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℂ ι)
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hm : overlapSq f g = S.mode.val) (x y a b : Bool) :
    S.table A B x y a b =
      ∑ r : Bool, ∑ t : Bool,
        S.flagged (spin f g (Circuit.analyser (π/2) (Circuit.alice x))
          (Circuit.analyser (π/2) (-Circuit.bob y)) r t) / S.success *
        A.channel (Circuit.index r) (Circuit.index a) *
        B.channel (Circuit.index t) (Circuit.index b) := by
  simp only [S.condition f g hf hg hm, Fintype.sum_bool, Circuit.index,
    Bool.false_eq_true, ↓reduceIte, table, recorded, observed, Fin.sum_univ_two]
  ring

/-- Equality of equatorial data with a matched-contrast ion experiment.
No equivalence of the full states or of preparation rates is asserted. -/
theorem equivalent (θ φ : ℝ) (h : IonBell.contrast θ φ = S.visibility) :
    S.table A B = IonBell.table A B θ φ := by
  simp only [table, IonBell.table, IonBell.fringe, h]

private theorem response :
    IonBell.contrast (π/4) (arcsin S.visibility) = S.visibility := by
  rw [IonBell.contrast, show 2 * (π/4) = π/2 by ring, sin_pi_div_two,
    one_mul, sin_arcsin (by linarith [S.visibility_mem.1]) S.visibility_mem.2]

theorem valid : Fine.Valid (S.table A B) := by
  rw [S.equivalent A B _ _ S.response]
  exact IonBell.valid ..

theorem no_signal : Fine.NoSignalling (S.table A B) := recorded_noSignalling ..

theorem score :
    Fine.score (S.table A B) false false =
      2 * A.offset * B.offset + 2 * √2 * A.gain * B.gain * S.visibility := by
  rw [S.equivalent A B _ _ S.response, IonBell.score, S.response]

theorem local_iff :
    S.table A B ∈ Fine.localPolytope ↔
      |A.offset * B.offset + √2 * A.gain * B.gain * S.visibility| ≤ 1 := by
  rw [S.equivalent A B _ _ S.response, IonBell.local_iff, S.response]

/-- Distinguishable photons or a pure background sample give a local
table under arbitrary local readout errors. -/
theorem control (h : S.mode.val = 0 ∨ S.survive = 0) :
    S.table A B ∈ Fine.localPolytope := by
  have hz : S.visibility = 0 := by
    rcases h with h | h <;> simp [visibility, trueFraction, signal, h]
  rw [S.equivalent A B 0 0 (by simp [IonBell.contrast, hz])]
  exact IonBell.no_transfer _ _ _

/-- Correlation of the recorded outcomes at arbitrary azimuths. -/
def observedCorr (p q : ℝ) : ℝ :=
  Bell.corr (observed A B (fair (S.visibility * cos (p + q))))

theorem optimal (hg : 0 ≤ A.gain * B.gain) (hb : 0 ≤ A.offset * B.offset)
    (p p' q q' : ℝ) :
    |Bell.bellS (S.observedCorr A B) p p' q q'| ≤ Fine.score (S.table A B) false false := by
  have he : S.observedCorr A B = IonBell.observedCorr A B (π/4) (arcsin S.visibility) := by
    funext u v
    rw [IonBell.observedCorr, IonBell.fringe, S.response, observedCorr]
  rw [S.equivalent A B _ _ S.response, he]
  apply IonBell.optimal A B _ _ _ hg hb
  rw [S.response]
  exact S.visibility_mem.1

end Setup

/-- Matched packets, perfect transport and no false flags. -/
def perfect : Setup :=
  ⟨⟨1, by norm_num [Set.mem_Icc]⟩, ⟨1, by norm_num [Set.mem_Icc]⟩,
    ⟨0, by norm_num [Set.mem_Icc]⟩, ⟨1, by norm_num [Set.mem_Icc]⟩, by norm_num⟩

def ideal : Fine.Table := perfect.table .ideal .ideal

theorem ideal_eq : ideal = Circuit.ideal := by
  rw [ideal, ← IonBell.ideal]
  apply Setup.equivalent
  rw [IonBell.contrast, show 2 * (π/4) = π/2 by ring, sin_pi_div_two]
  norm_num [Setup.visibility, Setup.trueFraction, Setup.success, Setup.signal,
    Setup.survive, Setup.background, perfect]

/-- Unequal arm transmissions of 80% and 50%, a 1/600 chance of a
false flag conditional on loss, and 99% two-photon interference visibility. -/
def exampleSetup : Setup :=
  ⟨⟨4/5, by norm_num [Set.mem_Icc]⟩, ⟨1/2, by norm_num [Set.mem_Icc]⟩,
    ⟨1/600, by norm_num [Set.mem_Icc]⟩, ⟨99/100, by norm_num [Set.mem_Icc]⟩, by norm_num⟩

theorem design_success : exampleSetup.success = 101/1000 := by
  norm_num [Setup.success, Setup.signal, Setup.survive, Setup.background, exampleSetup]

theorem design_fidelity : exampleSetup.fidelity = 399/404 := by
  norm_num [Setup.fidelity, Setup.trueFraction, Setup.success, Setup.background, Setup.signal, Setup.survive,
    exampleSetup]

theorem design_visibility : exampleSetup.visibility = 99/101 := by
  norm_num [Setup.visibility, Setup.trueFraction, Setup.success, Setup.background, Setup.signal, Setup.survive,
    exampleSetup]

/-- Alice's bright trigger probability is 99% and her dark trigger probability is 1%. -/
def aliceReadout : Readout :=
  ⟨99/100, 1/100, by norm_num [Set.mem_Icc], by norm_num [Set.mem_Icc]⟩

/-- Bob has a 98% bright trigger probability and a 1% dark trigger probability. -/
def bobReadout : Readout := calibrated

theorem robust (S : Setup) (hv : 98/100 ≤ S.visibility) :
    81/100 ≤ CHSH.Settings.uniform.game (S.table aliceReadout bobReadout) := by
  rw [CHSH.Settings.uniform_game (S.valid ..), S.score]
  have hs : 14/10 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := mul_le_mul hs hv (by norm_num) (sqrt_nonneg _)
  norm_num [aliceReadout, bobReadout, calibrated, Readout.offset, Readout.gain]
  linarith only [hh]

def design : Fine.Table := exampleSetup.table aliceReadout bobReadout

theorem design_valid : Fine.Valid design := exampleSetup.valid ..

theorem design_win : 81/100 ≤ CHSH.Settings.uniform.game design :=
  robust exampleSetup (by rw [design_visibility]; norm_num)

end
end PhyslibQuantumOptics.Remote
