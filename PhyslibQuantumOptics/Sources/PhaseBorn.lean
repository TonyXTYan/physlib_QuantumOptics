/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ParityPhase
import PhyslibQuantumOptics.Sources.PhaseOverlap

/-!
# Born probabilities for displaced parity in phase space

The local even and odd projectors apply to complex amplitudes on the
position plane. They commute across stations and each is idempotent.
Their expectation in the squeezed state combines the three Gaussian
overlaps. Changing variables in the reflected terms identifies that
expectation with the integrated squared norm of the projected state.
The two derivations use the whole plane, including zero displacement
and zero squeezing.
-/

namespace PhyslibQuantumOptics.CV.Phase

open MeasureTheory
open Parity (sign)
open scoped ComplexConjugate
noncomputable section

variable (f : ℝ → ℝ → ℂ) (a b : ℂ) (i j : Bool)

/-- The first station projects onto the signed eigenspace of the
reflection twisted by the local momentum displacement. -/
def first (a : ℂ) (i : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (f x y + sign i * kick a x * f (2*a.re-x) y) / 2

/-- The corresponding operation on the second coordinate. -/
def second (b : ℂ) (j : Bool) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (f x y + sign j * kick b y * f x (2*b.re-y)) / 2

theorem commute : first a i (second b j f) = second b j (first a i f) := by
  funext x y
  unfold first second
  ring

private theorem kick_conj (a : ℂ) (x : ℝ) : kick a (2*a.re-x) = conj (kick a x) := by
  have hn : kick a x ≠ 0 := norm_ne_zero_iff.mp (by rw [kick_norm]; norm_num)
  apply mul_left_cancel₀ hn
  rw [kick_twice, Complex.mul_conj, Complex.normSq_eq_norm_sq, kick_norm]
  norm_num

private theorem sign_pair (i : Bool) (a : ℂ) (x : ℝ) :
    ((sign i : ℂ) * kick a x) * ((sign i : ℂ) * kick a (2*a.re-x)) = 1 := by
  rw [mul_mul_mul_comm, kick_twice]
  cases i <;> norm_num [sign]

private theorem first_reflect (x y : ℝ) :
    first a i f (2*a.re-x) y = sign i * conj (kick a x) * first a i f x y := by
  unfold first
  rw [sub_sub_cancel, ← kick_conj]
  linear_combination -(f (2*a.re-x) y / 2) * sign_pair i a x

private theorem second_reflect (x y : ℝ) :
    second b j f x (2*b.re-y) = sign j * conj (kick b y) * second b j f x y := by
  unfold second
  rw [sub_sub_cancel, ← kick_conj]
  linear_combination -(f x (2*b.re-y) / 2) * sign_pair j b y

theorem first_idempotent : first a i (first a i f) = first a i f := by
  funext x y
  rw [first, first_reflect, ← kick_conj, ← mul_assoc, sign_pair]
  ring

theorem second_idempotent : second b j (second b j f) = second b j f := by
  funext x y
  rw [second, second_reflect, ← kick_conj, ← mul_assoc, sign_pair]
  ring

/-- Amplitude of the sector selected by the pair of parity results. -/
def project (f : ℝ → ℝ → ℂ) (a b : ℂ) (i j : Bool) := first a i (second b j f)

private theorem project_left (x y : ℝ) :
    project f a b i j (2*a.re-x) y = sign i * conj (kick a x) * project f a b i j x y :=
  first_reflect ..

private theorem project_right (x y : ℝ) :
    project f a b i j x (2*b.re-y) = sign j * conj (kick b y) * project f a b i j x y := by
  unfold project
  rw [commute, second_reflect]

private theorem orbit (x y : ℝ) :
    let g := project f a b i j
    let w := fun s t => conj (f s t) * g s t
    (↑(‖g x y‖^2) : ℂ) = (1/4 : ℂ) *
      (w x y + w (2*a.re-x) y + w x (2*b.re-y) + w (2*a.re-x) (2*b.re-y)) := by
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    project_left, project_right, project_left, project_right]
  simp only [project, first, second, map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal]
  ring

/-- Integrability and integral of a function on the position plane. -/
private def Value (g : ℝ → ℝ → ℂ) (m : ℂ) : Prop :=
  Integrable (fun z : ℝ × ℝ => g z.1 z.2) (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, g z.1 z.2 ∂volume.prod volume) = m

namespace Value

variable {g h : ℝ → ℝ → ℂ} {s t : ℂ}

private theorem add (hg : Value g s) (hh : Value h t) :
    Value (fun x y => g x y + h x y) (s+t) :=
  ⟨hg.1.add hh.1, by rw [integral_add hg.1 hh.1, hg.2, hh.2]⟩

private theorem scale (hg : Value g s) (c : ℂ) :
    Value (fun x y => c * g x y) (c*s) :=
  ⟨hg.1.const_mul c, by rw [integral_const_mul, hg.2]⟩

private theorem change (hg : Value g s)
    {l m : ℝ → ℝ} (hl : MeasurePreserving l volume volume)
    (hm : MeasurePreserving m volume volume) :
    Value (fun x y => g (l x) (m y)) s := by
  have hp := hl.prod hm
  refine ⟨hp.integrable_comp_of_integrable hg.1, ?_⟩
  have h := integral_map hp.measurable.aemeasurable
    (f := fun z : ℝ × ℝ => g z.1 z.2) (by rw [hp.map_eq]; exact hg.1.aestronglyMeasurable)
  rw [hp.map_eq, hg.2] at h
  exact h.symm

private theorem of_norm {w : ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : ℝ × ℝ => g z.1 z.2))
    (he : ∀ x y, ‖g x y‖ = w x y)
    (hw : (∀ x, Integrable (w x)) ∧ Integrable (fun x => ∫ y, w x y))
    (hs : (∫ x, ∫ y, g x y) = s) : Value g s := by
  have hi : Integrable (fun z : ℝ × ℝ => g z.1 z.2) (volume.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      have hcx := hc.comp (continuous_const (y := x) |>.prodMk continuous_id')
      apply (integrable_norm_iff hcx.aestronglyMeasurable).mp
      change Integrable (fun y => ‖g x y‖)
      simp_rw [he]
      exact hw.1 x
    · simp_rw [he]
      exact hw.2
  exact ⟨hi, (integral_prod _ hi).trans hs⟩

private theorem phased {r : ℝ} {l m : ℝ → ℝ} {k : ℝ → ℝ → ℂ}
    (hl : Continuous l) (hm : Continuous m)
    (hk : Continuous (fun z : ℝ × ℝ => k z.1 z.2)) (hn : ∀ x y, ‖k x y‖ = 1)
    (hw : (∀ x, Integrable (fun y => psi r x y * psi r (l x) (m y))) ∧
      Integrable (fun x => ∫ y, psi r x y * psi r (l x) (m y)))
    (hs : (∫ x, ∫ y, (↑(psi r x y * psi r (l x) (m y)) : ℂ) * k x y) = s) :
    Value (fun x y => (↑(psi r x y * psi r (l x) (m y)) : ℂ) * k x y) s := by
  refine of_norm ?_ ?_ hw hs
  · exact Continuous.mul (by unfold psi quad; fun_prop) hk
  · intro x y
    have hp (t u : ℝ) : 0 ≤ psi r t u := by unfold psi; positivity
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hp ..) (hp ..))]

end Value

/-- The real squeezed amplitude regarded as a complex wavefunction. -/
def wave (r x y : ℝ) : ℂ := psi r x y

variable (r : ℝ)

private theorem expectation :
    Value (fun x y => conj (wave r x y) * project (wave r) a b i j x y)
      ((1 + sign i * marginal r a + sign j * marginal r b +
        sign i * sign j * joint r a b) / 4 : ℝ) := by
  have h₀ := Value.phased (r := r) (l := id) (m := id) (k := fun _ _ => 1) (s := 1)
    continuous_id continuous_id continuous_const (by simp) (normal_integrable r)
    (by simp only [id, mul_one, integral_complex_ofReal, normal, Complex.ofReal_one])
  have h₁ := Value.phased (r := r) (l := fun x => 2*a.re-x) (m := id)
    (k := fun x _ => kick a x) (by fun_prop) continuous_id (by unfold kick; fun_prop)
    (fun x _ => kick_norm _ _) (left_integrable r a.re) (left_overlap r a)
  have h₂ := Value.phased (r := r) (l := id) (m := fun y => 2*b.re-y)
    (k := fun _ y => kick b y) continuous_id (by fun_prop) (by unfold kick; fun_prop)
    (fun _ y => kick_norm _ _) (right_integrable r b.re) (right_overlap r b)
  have h₃ := Value.phased (r := r) (l := fun x => 2*a.re-x) (m := fun y => 2*b.re-y)
    (k := fun x y => kick a x * kick b y) (s := joint r a b)
    (by fun_prop) (by fun_prop) (by unfold kick; fun_prop)
    (by simp [kick_norm]) (joint_integrable r a.re b.re)
    (by simpa only [mul_assoc] using joint_overlap r a b)
  have h := (((h₀.add (h₁.scale (sign i))).add (h₂.scale (sign j))).add
    (h₃.scale (↑(sign i) * ↑(sign j)))).scale (1/4)
  convert h using 1
  · funext x y
    simp only [wave, project, first, second, id, Complex.ofReal_mul, Complex.conj_ofReal]
    ring
  · push_cast
    ring

private theorem mass :
    Value (fun x y => (↑(‖project (wave r) a b i j x y‖^2) : ℂ))
      ((1 + sign i * marginal r a + sign j * marginal r b +
        sign i * sign j * joint r a b) / 4 : ℝ) := by
  have h := expectation a b i j r
  have h₀ := MeasurePreserving.id (volume : Measure ℝ)
  have h₁ := volume.measurePreserving_sub_left (2*a.re)
  have h₂ := volume.measurePreserving_sub_left (2*b.re)
  have hm := (((h.add (h.change h₁ h₀)).add (h.change h₀ h₂)).add
    (h.change h₁ h₂)).scale (1/4)
  convert hm using 1
  · funext x y
    exact orbit (wave r) a b i j x y
  · ring

/-- Each table entry is the expectation of the two commuting projectors. -/
theorem born_cell (r : ℝ) (u v : Bool → ℂ) (x y i j : Bool) :
    (∫ s : ℝ, ∫ t : ℝ,
      conj (wave r s t) * project (wave r) (u x) (v y) i j s t) =
    (table r u v x y i j : ℂ) := by
  have h := expectation (u x) (v y) i j r
  exact (integral_prod _ h.1).symm.trans h.2

/-- The squared norm is integrable for all finite centres and both bits. -/
theorem born_integrable (r : ℝ) (a b : ℂ) (i j : Bool) :
    Integrable (fun z : ℝ × ℝ => ‖project (wave r) a b i j z.1 z.2‖^2) (volume.prod volume) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_:ℝ))] using
    (mass a b i j r).1.norm

/-- Equivalently, each recorded probability is the squared norm of
the projected pair. This includes both odd results and the vacuum sector. -/
theorem born_norm (r : ℝ) (u v : Bool → ℂ) (x y i j : Bool) :
    (∫ s : ℝ, ∫ t : ℝ, ‖project (wave r) (u x) (v y) i j s t‖^2) = table r u v x y i j := by
  have h := mass (u x) (v y) i j r
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [← integral_complex_ofReal]
  exact (integral_prod _ h.1).symm.trans h.2

end
end PhyslibQuantumOptics.CV.Phase
