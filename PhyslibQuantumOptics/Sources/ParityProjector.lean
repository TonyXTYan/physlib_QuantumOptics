/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Joint displaced-parity projections on the position wavefunction

A real displacement changes the centre of reflection. Each reflection
has two eigenvalues. The bits false and true denote even (+1) and
odd (−1) respectively. Project onto a pair of eigenspaces by averaging
over the two commuting reflections with the corresponding signs.

For a real wavefunction, the squared norm of this projection gives the
probability of that pair of bits. The formula `projected_mass` uses only
the normalisation and three reflection overlaps, including integrability
of each of the four terms. All integrals are over both complete axes.
-/

namespace PhyslibQuantumOptics.CV.Parity

open MeasureTheory

noncomputable section

/-- Even gives +1 and odd gives −1. -/
def sign (i : Bool) : ℝ := if i then -1 else 1

/-- Joint projection onto displaced parity eigenspaces at centres a and b. -/
def project (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ) : ℝ :=
  (f x y + sign i * f (2*a-x) y + sign j * f x (2*b-y) +
    sign i * sign j * f (2*a-x) (2*b-y)) / 4

variable (f : ℝ → ℝ → ℝ) (a b : ℝ) (i j : Bool) (x y : ℝ)

theorem reflect_left :
    project f a b i j (2*a-x) y = sign i * project f a b i j x y := by
  cases i <;> cases j <;> simp [project, sign, sub_sub_cancel] <;> ring

theorem reflect_right :
    project f a b i j x (2*b-y) = sign j * project f a b i j x y := by
  cases j <;> simp [project, sign, sub_sub_cancel] <;> ring

/-- The four projections together recover the entire incident amplitude. -/
theorem complete :
    ∑ u : Bool, ∑ v : Bool, project f a b u v x y = f x y := by
  simp [project, sign]
  ring

/-- A second measurement at the same centres retains exactly the first sector. -/
theorem repeat_project (k l : Bool) :
    project (project f a b i j) a b k l x y =
      if (k,l) = (i,j) then project f a b i j x y else 0 := by
  unfold project
  simp only [sub_sub_cancel]
  cases i <;> cases j <;> cases k <;> cases l <;> simp [sign] <;> ring

/-- A finite iterated integral on the whole position plane, with its value. -/
def Mass (g : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  ((∀ x, Integrable (g x)) ∧ Integrable (fun x => ∫ y, g x y)) ∧
    (∫ x, ∫ y, g x y) = m

namespace Mass

variable {g h : ℝ → ℝ → ℝ} {u v : ℝ}

private theorem add (hg : Mass g u) (hh : Mass h v) :
    Mass (fun x y => g x y + h x y) (u + v) := by
  refine ⟨⟨fun x => (hg.1.1 x).add (hh.1.1 x), ?_⟩, ?_⟩
  · simp_rw [fun x => integral_add (hg.1.1 x) (hh.1.1 x)]
    exact hg.1.2.add hh.1.2
  · simp_rw [fun x => integral_add (hg.1.1 x) (hh.1.1 x)]
    rw [integral_add hg.1.2 hh.1.2, hg.2, hh.2]

private theorem scale (hg : Mass g u) (c : ℝ) :
    Mass (fun x y => c * g x y) (c * u) := by
  refine ⟨⟨fun x => (hg.1.1 x).const_mul c, ?_⟩, ?_⟩
  · simp_rw [integral_const_mul]
    exact hg.1.2.const_mul c
  · simp_rw [integral_const_mul, hg.2]

private theorem left (hg : Mass g u) (c : ℝ) :
    Mass (fun x y => g (c-x) y) u := by
  refine ⟨⟨fun x => hg.1.1 _, hg.1.2.comp_sub_left c⟩, ?_⟩
  exact (integral_sub_left_eq_self (fun x => ∫ y, g x y) volume c).trans hg.2

private theorem right (hg : Mass g u) (c : ℝ) :
    Mass (fun x y => g x (c-y)) u := by
  refine ⟨⟨fun x => (hg.1.1 x).comp_sub_left c, ?_⟩, ?_⟩
  · simp_rw [fun x => integral_sub_left_eq_self (g x) volume c]
    exact hg.1.2
  · simp_rw [fun x => integral_sub_left_eq_self (g x) volume c]
    exact hg.2

end Mass

/-- The probability of a joint parity result from the three reflection
overlaps of a normalised real state. The other three probabilities use
the same overlaps with different signs. -/
theorem projected_mass {u v w : ℝ}
    (hn : Mass (fun x y => f x y * f x y) 1)
    (ha : Mass (fun x y => f x y * f (2*a-x) y) u)
    (hb : Mass (fun x y => f x y * f x (2*b-y)) v)
    (hab : Mass (fun x y => f x y * f (2*a-x) (2*b-y)) w) :
    Mass (fun x y => (project f a b i j x y)^2)
      ((1 + sign i * u + sign j * v + sign i * sign j * w) / 4) := by
  let p := project f a b i j
  let m := (1 + sign i * u + sign j * v + sign i * sign j * w) / 4
  have hp : Mass (fun x y => f x y * p x y) m := by
    have h := (((hn.add (ha.scale (sign i))).add (hb.scale (sign j))).add
        (hab.scale (sign i * sign j))).scale (1/4)
    convert h using 1
    · funext x y
      unfold p project
      ring
    · unfold m
      ring
  have h := (((hp.add (hp.left (2*a))).add (hp.right (2*b))).add
      ((hp.left (2*a)).right (2*b))).scale (1/4)
  convert h using 1
  · funext x y
    unfold p
    rw [reflect_left, reflect_right, reflect_left, reflect_right]
    unfold project
    ring
  · change m = _
    ring

end
end PhyslibQuantumOptics.CV.Parity
