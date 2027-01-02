/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.Franson

/-!
# A local simulation of the three Franson peaks

A setting-independent source supplies three fair bits. The first guesses
Alice's setting, the second proposes her output, and the third is Bob's
time tag. The stations always report a port and a time. Alice matches
Bob's tag precisely when the guess was right. Bob samples a port given
only his own setting and the source bits. The two stations use independent
local randomness conditional on those bits.

* `any_fringe` reproduces an arbitrary fair central table and two uniform
  side peaks, with weights 1/2, 1/4 and 1/4 respectively.
* `simulation` includes the Franson settings with conditional score 2√2.
  The model reproduces the relative-delay histogram with both output
  labels. No distribution of absolute times relative to an external
  clock is asserted.
-/

namespace PhyslibQuantumOptics.PhotonCHSH.Franson

open Eberhard

noncomputable section

/-- Guess, proposed output and reference tag. All eight plans have weight 1/8. -/
abbrev Plan := Bool × Bool × Bool

/-- A local conditional distribution of a port bit and a time tag.
The arguments are the plan, own setting, port and tag, in that order. -/
structure Station where
  mass : Plan → Bool → Bool → Bool → ℝ
  nonneg : ∀ p x a t, 0 ≤ mass p x a t
  total : ∀ p x, ∑ a, ∑ t, mass p x a t = 1

/-- Relative-delay histogram from two conditionally independent stations.
The early peak has Alice's tag false and Bob's true. -/
def histogram (U V : Station) (x y a b : Bool) (k : Peak) : ℝ :=
  (∑ p : Plan, match k with
    | .early => U.mass p x a false * V.mass p y b true
    | .central => U.mass p x a false * V.mass p y b false +
                  U.mass p x a true * V.mass p y b true
    | .late => U.mass p x a true * V.mass p y b false) / 8

/-- A single pair of stations and the uniform shared plan reproduce every
port and delay cell at every setting pair. -/
def LocalPeaks (P : Bool → Bool → Bool → Bool → Peak → ℝ) : Prop :=
  ∃ U V : Station, P = histogram U V

/-- A correct guess gives the proposed output at the shared time.
On a wrong guess report a fresh fair bit at the other time. -/
def alice : Station where
  mass p x a t :=
    if p.1 = x then (if p.2.1 = a ∧ p.2.2 = t then 1 else 0)
    else (if p.2.2 = t then 0 else 1 / 2)
  nonneg p x a t := by split <;> split <;> norm_num
  total p x := by
    rcases p with ⟨g,c,r⟩
    simp only [Fintype.sum_bool]
    cases c <;> cases r <;> by_cases h : g = x <;> norm_num [h]

private theorem row {q : Law} (hq : Fair q) (g y c : Bool) :
    ∑ b, q.cell g y c b = 1 / 2 := by
  have h := (q.left g y).trans (hq g y).1
  cases c
  · have ht := q.total g y
    rw [Fintype.sum_bool] at ht
    linarith
  · exact h

private theorem column {q : Law} (hq : Fair q) (g y b : Bool) :
    q.cell g y true b + q.cell g y false b = 1 / 2 := by
  have h := (q.right g y).trans (hq g y).2
  have ht := q.total g y
  simp only [Fintype.sum_bool] at h ht
  cases b <;> linarith

/-- Bob's response conditions the target table on the guess and proposed
bit, without knowledge of Alice's actual setting or output. -/
def bob (q : Law) (hq : Fair q) : Station where
  mass p y b t := if p.2.2 = t then 2 * q.cell p.1 y p.2.1 b else 0
  nonneg p y b t := by split <;> first | exact mul_nonneg (by norm_num) (q.nonneg ..) | exact le_rfl
  total p y := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, row hq]
    norm_num

/-- A candidate histogram with the designated conditional law q and
independent fair outputs in both side peaks. -/
def fringePeaks (q : Law) (x y a b : Bool) : Peak → ℝ
  | .early | .late => 1/16
  | .central => q.cell x y a b / 2

/-- Equality of every histogram entry, including all the rejected trials. -/
theorem reproduce (q : Law) (hq : Fair q) :
    fringePeaks q = histogram alice (bob q hq) := by
  funext x y a b k
  cases k
  · cases x <;> simp [fringePeaks, histogram, Fintype.sum_prod_type, alice, bob] <;>
      linarith [column hq true y b, column hq false y b]
  · cases x <;> cases a <;>
      simp [fringePeaks, histogram, Fintype.sum_prod_type, alice, bob] <;> ring
  · cases x <;> simp [fringePeaks, histogram, Fintype.sum_prod_type, alice, bob] <;>
      linarith [column hq true y b, column hq false y b]

/-- Any fair central law, even one with a maximal conditional violation,
is compatible with these three relative-delay peaks from a local model. -/
theorem any_fringe (q : Law) (hq : Fair q) : LocalPeaks (fringePeaks q) :=
  ⟨alice, bob q hq, reproduce q hq⟩

/-- Each four-setting Franson experiment has a local relative-delay model.
The central filter compares both tags, so the set of retained plans may
change with a choice of setting despite its constant weight. -/
theorem simulation (A B : Bool → ℝ) : LocalPeaks (peak A B) := by
  have h : peak A B = fringePeaks (path A B) := by
    funext x y a b k
    cases k
    · exact (sides A B x y a b).1
    · exact central A B x y a b
    · exact (sides A B x y a b).2
  rw [h]
  exact any_fringe _ (path_fair A B)

end
end PhyslibQuantumOptics.PhotonCHSH.Franson
