/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.LinearOptics.HongOuMandel
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Two matter–photon links at a central splitter

Alice emits (|0,H⟩ + |1,V⟩)/√2 and Bob emits (|0,V⟩ − |1,H⟩)/√2.
The latter convention implements the fixed local correction for a
singlet herald. The photons occupy independent unit wave packets f and g,
each independent of its own polarisation. There is one photon per arm.
The central detector accepts one photon in each output port of a
balanced splitter, with opposite polarisations in either order.

* `opposite` restricts the joint atomic and optical amplitude to the
  accepted polarisation sector. The splitter preserves this sector.
* `joint` traces both wave packets with the two-photon interference law.
  The atomic effect is any bra with entries u and v on |00⟩ and |11⟩.
* `bell_weight` gives the joint probability of this herald and a Φ⁺
  test of the remote atoms. Neither transmission loss nor accidental
  heralds are included here.
-/

namespace PhyslibQuantumOptics.Remote

open Complex
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] (f g : EuclideanSpace ℂ ι)

/-- H is false and V is true. The product wave packet keeps its amplitude
when the two polarisation choices are distinguished. The common factor
1/2 of the two links is restored in `weight`. -/
def histories (u v : ℂ) (x y : Bool × ι) : ℂ :=
  (if x.1 = y.1 then 0 else if x.1 then -v else u) * (f x.2 * g y.2)

/-- Contract the atomic indices of the two matter–photon links with a
test bra M. The initial two-link state has the same scale for all four
pairs of photon polarisations. -/
def input (M : Bool → Bool → ℂ) (x y : Bool × ι) : ℂ :=
  (if y.1 then 1 else -1) * M x.1 (!y.1) * (f x.2 * g y.2) / 2

omit [Fintype ι] in
theorem opposite (M : Bool → Bool → ℂ) (x y : Bool × ι) :
    (if x.1 = y.1 then 0 else input f g M x y) =
      histories f g (M false false) (M true true) x y / 2 := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  cases a <;> cases b <;> simp [input, histories]

omit [Fintype ι] in
/-- Selecting the opposite-polarisation sector before the splitter
agrees with testing the two output labels after it. -/
theorem preserves (M : Bool → Bool → ℂ) (a b : Fin 2) (x y : Bool × ι) :
    twoPhotonOut balanced (inputState (histories f g (M false false) (M true true)))
      (a,x) (b,y) / 2 =
    if x.1 = y.1 then 0 else
      twoPhotonOut balanced (inputState (input f g M)) (a,x) (b,y) := by
  have hx := opposite f g M x y
  have hy := opposite f g M y x
  simp only [twoPhotonOut, Fin.sum_univ_two, inputState, Fin.isValue, zero_ne_one,
    one_ne_zero, and_true, and_false, ↓reduceIte, zero_add, add_zero]
  split <;> rename_i h
  · rw [ite_eq_left h] at hx
    rw [ite_eq_left h.symm] at hy
    linear_combination -balanced.e a 0 * balanced.e b 1 * (Real.sqrt 2 : ℂ)⁻¹ * hx -
      balanced.e a 1 * balanced.e b 0 * (Real.sqrt 2 : ℂ)⁻¹ * hy
  · rw [ite_eq_right h] at hx
    rw [ite_eq_right (Ne.symm h)] at hy
    linear_combination -balanced.e a 0 * balanced.e b 1 * (Real.sqrt 2 : ℂ)⁻¹ * hx -
      balanced.e a 1 * balanced.e b 0 * (Real.sqrt 2 : ℂ)⁻¹ * hy

/-- Joint weight of the accepted optical event and the atomic bra. This is
a probability for unit packets and a normalised bra.
The common scale is squared, and both output orderings are retained. -/
def weight (u v : ℂ) : ℝ :=
  coincProb (twoPhotonOut balanced (inputState (histories f g u v))) / 4

private theorem regroup {K : Type} [AddCommMonoid K] (h : (Bool × ι) → (Bool × ι) → K) :
    (∑ x, ∑ y, h x y) = ∑ a : Bool, ∑ b : Bool, ∑ i, ∑ j, h (a,i) (b,j) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem size (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (u v : ℂ) :
    normSqAmp (histories f g u v) = normSq u + normSq v := by
  have h := normSqAmp_product f g
  rw [hf, hg, one_pow, one_mul] at h
  unfold normSqAmp at h ⊢
  rw [regroup]
  simp only [Fintype.sum_bool, histories, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, zero_mul, map_zero, Finset.sum_const_zero, zero_add, add_zero,
    Complex.normSq_mul (u), Complex.normSq_mul (-v), normSq_neg,
    ← Finset.mul_sum, h]
  ring

private theorem exchange (u v : ℂ) :
    swapInner (histories f g u v) =
      -(conj u * v + conj v * u) * (↑(‖inner ℂ f g‖ ^ 2) : ℂ) := by
  rw [← swapInner_product f g]
  unfold swapInner
  rw [regroup]
  simp only [Fintype.sum_bool, histories, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, zero_mul, map_zero, Finset.sum_const_zero, zero_add, add_zero]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_neg]
  ring

/-- The squared wave-packet overlap, also the visibility of the
two-photon interference dip for equal polarisations. -/
def overlapSq : ℝ := ‖inner ℂ f g‖ ^ 2

theorem joint (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (u v : ℂ) :
    weight f g u v = (normSq u + normSq v + 2 * overlapSq f g * (u * conj v).re) / 8 := by
  rw [weight, coincProb_out, balanced_T, balanced_R, size f g hf hg, exchange,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.add_re]
  simp only [overlapSq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The Φ⁺ ket has equal real coefficients on the two accepted
histories. The joint weight equals fidelity times herald probability. -/
theorem bell_weight (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    let s := (↑(Real.sqrt 2 / 2 : ℝ) : ℂ)
    weight f g s s = (1 + overlapSq f g) / 8 := by
  intro s
  rw [joint f g hf hg, Complex.mul_conj, Complex.ofReal_re]
  have hs : normSq s = 1/2 := by
    rw [show s = (↑(Real.sqrt 2 / 2 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal,
      PhyslibQuantumMechanics.Bell.half_sq]
  rw [hs]
  ring

end
end PhyslibQuantumOptics.Remote
