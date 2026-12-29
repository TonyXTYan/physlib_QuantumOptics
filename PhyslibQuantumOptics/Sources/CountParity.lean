/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.BellReadout
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Parity from independent threshold gates

Each position has its own gate. A true input supplies one designated
signal, a false input supplies none. A click toggles the output parity,
a blank gate leaves it unchanged. The gates are independent conditional
on the ideal string and have a common efficiency and background.

This describes resolved fluorescence decisions. A single unresolved
threshold detector on the entire ensemble would have a different law.
-/

namespace PhyslibQuantumOptics.CountParity

open Eberhard PhyslibQuantumMechanics

noncomputable section

variable (D : Counter)

/-- Recursively sum both possible decisions at every gate. -/
def report : List Bool → Bool → ℝ
  | [], a => if a then 0 else 1
  | i :: l, a => D.kernel i false * report l a + D.kernel i true * report l (!a)

theorem nonneg (l : List Bool) (a : Bool) : 0 ≤ report D l a := by
  induction l generalizing a with
  | nil => cases a <;> norm_num [report]
  | cons i l ih =>
    exact add_nonneg (mul_nonneg (D.nonneg ..) (ih _)) (mul_nonneg (D.nonneg ..) (ih _))

theorem total (l : List Bool) : ∑ a, report D l a = 1 := by
  induction l with
  | nil => simp [report]
  | cons i l ih =>
    have h : ∑ a, report D l (!a) = 1 := by simpa [add_comm] using ih
    simp only [report, Finset.sum_add_distrib, ← Finset.mul_sum, ih, h, mul_one]
    simpa [add_comm] using D.total i

/-- Mean of the reported sign at one position. -/
def response (i : Bool) := 1 - 2 * D.response (if i then 1 else 0)

theorem moment (l : List Bool) :
    report D l false - report D l true = (l.map (response D)).prod := by
  induction l with
  | nil => norm_num [report]
  | cons i l ih =>
    simp only [report, List.map_cons, List.prod_cons, ← ih, Bool.not_false, Bool.not_true]
    simp [response, Counter.kernel]
    ring

theorem report_eq (l : List Bool) (a : Bool) :
    report D l a = (1 + Circuit.sign a * (l.map (response D)).prod) / 2 := by
  have ht := total D l
  rw [Fintype.sum_bool] at ht
  rw [← moment]
  cases a <;> norm_num [Circuit.sign] <;> linarith

/-- Exchangeability of resolved gates is a consequence of the model. -/
theorem perm {l r : List Bool} (h : l.Perm r) (a : Bool) :
    report D l a = report D r a := by
  rw [report_eq, report_eq, (h.map _).prod_eq]

/-- k designated signals among N positions, with k ≤ N in applications. -/
def kernel (N k : ℕ) (a : Bool) : ℝ :=
  report D (List.replicate k true ++ List.replicate (N-k) false) a

theorem kernel_eq (N k : ℕ) (a : Bool) :
    kernel D N k a =
      (1 + Circuit.sign a * (response D true ^ k * response D false ^ (N-k))) / 2 := by
  simp [kernel, report_eq, List.prod_replicate]

/-- A fair random input sign gives this output mean. -/
def bias : ℝ := 1 - 2 * D.bg - D.gain

theorem response_sum :
    (response D true + response D false) / 2 = bias D := by
  simp [response, Counter.response, bias]
  ring

theorem response_difference :
    (-response D true + response D false) / 2 = D.gain := by
  simp [response, Counter.response]
  ring

theorem gain_mem : D.gain ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.1,
    (mul_le_of_le_one_right (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.2).trans
      (sub_le_self _ D.bg_mem.1)⟩

theorem bias_gain_le : |bias D| + D.gain ≤ 1 := by
  have he : D.gain ≤ 1 - D.bg :=
    mul_le_of_le_one_right (sub_nonneg.mpr D.bg_mem.2) D.eff_mem.2
  rw [← le_sub_iff_add_le, abs_le, bias]
  constructor <;> linarith [D.bg_mem.1]

/-- With zero background the bias is the probability of missing the
designated signal, while the transverse gain equals the efficiency. -/
theorem clean (p : Set.Icc (0:ℝ) 1) :
    bias (.clean p.val p.property) = 1 - p.val ∧
    (Counter.clean p.val p.property).gain = p.val := by
  simp [bias, Counter.clean, Counter.gain]

/-- A blind counter without background returns even on every string. -/
theorem blind (N k : ℕ) (a : Bool) :
    kernel (.clean 0 (by simp)) N k a = if a then 0 else 1 := by
  cases a <;> norm_num [kernel_eq, response, Circuit.sign, Counter.response,
    Counter.clean, Counter.gain]

end
end PhyslibQuantumOptics.CountParity
