/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityReadout
import PhyslibQuantumOptics.Sources.CVLimit
import PhyslibQuantumMechanics.Nonlocality.CircuitEvidence

/-!
# A finite displaced-parity experiment

Choose the squeeze and centres so that all four parity correlations
are rational. At least 99% independent retention of each whole parity
record suffices to certify a violation, including missed records as +1.
A control shows how retaining only double successes can hide locality
of the assigned table. This loss acts after the measurement.
-/

namespace PhyslibQuantumOptics.CV.Parity

open PhyslibQuantumMechanics Real
noncomputable section

/-- Squeeze parameter of the example, in oscillator units. -/
def squeeze := log 2

/-- Squared separation scale of the four centres. -/
def width := 4 * log (32/31)

/-- Ideal all-trial table with finite squeezing. -/
def sample := table squeeze (alice squeeze width) (bob squeeze width)

theorem sample_score :
    Fine.score sample false false = (31/32)^4 + 2*(31/32)^5 - (31/32)^36 := by
  rw [sample, score]
  exact layout_sample

theorem sample_floor : 226/100 ≤ Fine.score sample false false := by
  rw [sample_score]
  norm_num

theorem sample_nonlocal : sample ∉ Fine.localPolytope := by
  intro h
  have he := (local_iff ..).mp h false false
  change Fine.score sample false false ≤ 2 at he
  linarith [sample_floor]

/-- Alice and Bob keep independently announced parity results with
probabilities p and q. An absent result receives +1 on that trial. -/
def design (p q : Set.Icc (0:ℝ) 1) :=
  recorded squeeze (alice squeeze width) (bob squeeze width) p q

theorem design_valid (p q) : Fine.Valid (design p q) := recorded_valid ..

theorem design_win {p q : Set.Icc (0:ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 99/100 ≤ q.val) :
    31/40 ≤ CHSH.Settings.uniform.game (design p q) :=
  win_floor _ _ _ p q hp hq sample_floor

/-- Concrete unequal retention rates, assigning every failure. -/
def asymmetric := design ⟨99/100, by norm_num⟩ ⟨199/200, by norm_num⟩

theorem asymmetric_win : 31/40 ≤ CHSH.Settings.uniform.game asymmetric :=
  design_win (by norm_num) (by norm_num)

/-- At two thirds retention on each arm, the full assigned table has
a local model. The doubly retained sample has exactly the violating
law, cell by cell. -/
theorem selection_control :
    let e : Set.Icc (0:ℝ) 1 := ⟨2/3, by norm_num⟩
    design e e ∈ Fine.localPolytope ∧ sample ∉ Fine.localPolytope ∧
    ∀ x y a b, e.val * e.val * sample x y a b /
      (∑ i, ∑ j, e.val * e.val * sample x y i j) = sample x y a b := by
  intro e
  exact ⟨dropout_local _ _ _ e e (by norm_num [e]), sample_nonlocal,
    retained_cell _ _ _ e e (by norm_num [e]) (by norm_num [e])⟩

end
end PhyslibQuantumOptics.CV.Parity
