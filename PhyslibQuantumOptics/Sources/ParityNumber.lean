/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityProjector
import PhyslibQuantumMechanics.OneDimension.MehlerKernel

/-!
# Reflection measures the parity of the displaced number

In oscillator units the n-th translated level is Hₙ(x−a) times its
normalised Gaussian envelope. Reflection about a acts on that level
with eigenvalue (−1)ⁿ. The two-station projector therefore selects
precisely the indicated pair of number parities on product levels.
-/

namespace PhyslibQuantumOptics.CV.Parity

open MeasureTheory Polynomial PhyslibQuantumMechanics.Oscillator
noncomputable section

/-- Outcome bit of a definite occupation number. Zero photons are even. -/
def numberBit (n : ℕ) : Bool := if Even n then false else true

theorem number_sign (n : ℕ) : sign (numberBit n) = (-1:ℝ)^n := by
  rcases Nat.even_or_odd n with h | h
  · simp [numberBit, sign, h, h.neg_one_pow]
  · simp [numberBit, sign, Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

/-- Hermite wave of oscillator length one centred at a. -/
def level (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := hermiteWave 1 n (x-a)

/-- Translation preserves the orthonormality of the oscillator functions. -/
theorem level_inner (a : ℝ) (n k : ℕ) :
    (∫ x, level a n x * level a k x) = if n = k then 1 else 0 := by
  unfold level
  rw [integral_sub_right_eq_self (fun z => hermiteWave 1 n z * hermiteWave 1 k z) a,
    integral_hermiteWave_mul one_pos]

/-- The reflection about a is diagonal on the translated number levels. -/
theorem level_reflect (a : ℝ) (n : ℕ) (x : ℝ) :
    level a n (2*a-x) = sign (numberBit n) * level a n x := by
  unfold level hermiteWave
  rw [number_sign, show 2*a-x-a = -(x-a) by ring, neg_div, physHermite_neg, neg_sq]
  ring

/-- Each pair of displaced number levels passes exactly the projector
with the matching two parity bits. -/
theorem project_levels (a b : ℝ) (n k : ℕ) (i j : Bool) (x y : ℝ) :
    project (fun z t => level a n z * level b k t) a b i j x y =
      if (i,j) = (numberBit n, numberBit k) then level a n x * level b k y else 0 := by
  simp only [project, level_reflect]
  cases i <;> cases j <;> cases numberBit n <;> cases numberBit k <;>
    simp [sign] <;> ring

end
end PhyslibQuantumOptics.CV.Parity
