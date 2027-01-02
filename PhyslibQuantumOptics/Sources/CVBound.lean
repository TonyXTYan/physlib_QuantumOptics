/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.CVSource
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The sharp scalar inequality for Gaussian parity correlations

The correlation is a Gaussian of a distance. If three distances are
x, y and z, the fourth is at most their sum. We maximise the resulting
three-variable bound on a compact box. At any nonzero interior maximum
the three positive distances must agree. Otherwise Rolle's theorem
would give two positive stationary points of t exp(−t²).
-/

namespace PhyslibQuantumOptics.CV
open Real Set
noncomputable section

/-- Supremum over squeezing and real displaced-parity settings. -/
def ceiling : ℝ := 8/3 * exp (-(log 3)/8)

theorem ceiling_gt : 11/5 < ceiling := by
  have h : exp (-(log 3)/8)^8 = 1/3 := by
    rw [← exp_nat_mul, show (↑(8:ℕ):ℝ) * (-(log 3)/8) = -log 3 by norm_num; ring,
        exp_neg, exp_log (by norm_num)]
    ring
  have h' : 5/6 < exp (-(log 3)/8) := by
    by_contra! hc
    have he := pow_le_pow_left₀ (exp_pos _).le hc 8
    rw [h] at he
    norm_num at he
  unfold ceiling
  linarith

private def g (t : ℝ) := exp (-t^2)
private def slope (t : ℝ) := t * g t
private def objective (x y z : ℝ) := g x + g y + g z - g (x+y+z)

private theorem g_pos (t) : 0 < g t := exp_pos _
private theorem g_le (t) : g t ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
private theorem dg (t) : HasDerivAt g (-2 * slope t) t := by
  convert (((hasDerivAt_id' t).pow 2).neg.exp) using 1
  · rfl
  simp [slope, g]
  ring

private theorem dslope (t) : HasDerivAt slope (g t * (1 - 2*t^2)) t := by
  convert (hasDerivAt_id' t).mul (dg t) using 1
  · rfl
  unfold slope
  ring

private theorem intermediate {x y : ℝ} (hlt : x < y) (he : slope x = slope y) :
    ∃ t ∈ Ioo x y, 2 * t^2 = 1 := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_zero (f' := fun t => g t * (1 - 2*t^2))
    hlt (continuous_iff_continuousAt.mpr (fun x => (dslope x).continuousAt)).continuousOn he
    (fun t _ => dslope t)
  exact ⟨t,ht, by linarith [(mul_eq_zero.mp h).resolve_left (g_pos t).ne']⟩

private theorem ordered {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xt : x < t) (yt : y < t) (h : slope x = slope t) (k : slope y = slope t) :
    x = y := by
  suffices aux : ∀ a b : ℝ, 0 ≤ a → a < b → b < t →
      slope a = slope t → slope b = slope t → False by
    rcases lt_trichotomy x y with hlt|he|hgt
    · exact (aux x y hx hlt yt h k).elim
    · exact he
    · exact (aux y x hy hgt xt k h).elim
  intro a b ha hab hbt h₁ h₂
  obtain ⟨u,⟨hu,hb⟩,hu'⟩ := intermediate hab (h₁.trans h₂.symm)
  obtain ⟨v,⟨hv,_⟩,hv'⟩ := intermediate hbt h₂
  nlinarith [sq_lt_sq' (show -v < u by linarith) (show u < v by linarith)]

private theorem stationary {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (u : slope x = slope (x+y+z)) (v : slope y = slope (x+y+z))
    (w : slope z = slope (x+y+z)) : objective x y z ≤ ceiling := by
  by_cases h : x+y+z = 0
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    rw [ex,ey,ez]
    norm_num [objective, g]
    linarith [ceiling_gt]
  have hpos : 0 < slope (x+y+z) := mul_pos (lt_of_le_of_ne (by linarith) (Ne.symm h)) (g_pos _)
  have pos : ∀ t, slope t = slope (x+y+z) → 0 < t := by
    intro t ht
    exact pos_of_mul_pos_left (show 0 < t * g t from hpos.trans_eq ht.symm) (g_pos t).le
  have h₁ := pos x u
  have h₂ := pos y v
  have h₃ := pos z w
  have ex := ordered hx hy (by linarith) (by linarith) u v
  have ez := ordered hx hz (by linarith) (by linarith) u w
  subst y z
  have hu : exp (-x^2) = 3 * exp (-(x+x+x)^2) := by
    apply mul_left_cancel₀ h₁.ne'
    unfold slope g at u
    linear_combination u
  have he : exp (8*x^2) = 3 := by
    apply mul_right_cancel₀ (exp_pos (-(x+x+x)^2)).ne'
    rw [← exp_add, show 8*x^2 + -(x+x+x)^2 = -x^2 by ring, hu]
  have hl := congrArg log he
  rw [log_exp] at hl
  unfold objective ceiling g
  rw [show -(log 3) / 8 = -x^2 by linarith]
  linarith

private theorem gradient {x y z : ℝ} (hx : |x| < 2)
    (h : ∀ a ∈ Icc (-2:ℝ) 2, objective a y z ≤ objective x y z) :
    slope x = slope (x+y+z) := by
  have hm : IsLocalMax (fun a => objective a y z) x :=
    (isMaxOn_iff.mpr h).isLocalMax (Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2)
  have d := ((dg x).add_const (g y) |>.add_const (g z)).sub
    ((dg (x+y+z)).comp x (((hasDerivAt_id' x).add_const y).add_const z))
  have e := hm.hasDerivAt_eq_zero d
  linarith

private theorem swap (x y z) : objective x y z = objective y x z := by
  unfold objective
  rw [add_comm x y, add_comm (g x) (g y)]

private theorem rotate (x y z) : objective x y z = objective z x y := by
  unfold objective
  rw [show x+y+z = z+x+y by ring]
  ring

private theorem inside {x y z} (h : ceiling < objective x y z) : |x| < 2 := by
  by_contra! hx
  have hh : 4 ≤ x^2 := by nlinarith [sq_abs x]
  have he : g x ≤ 1/5 := by
    unfold g
    rw [exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by
      norm_num
      linarith [add_one_le_exp (x^2)])
  unfold objective at h
  linarith [g_le y, g_le z, g_pos (x+y+z), ceiling_gt]

private theorem control {x y z} (h : ceiling < objective x y z) :
    |x| < 2 ∧ |y| < 2 ∧ |z| < 2 :=
  ⟨inside h, inside (h.trans_eq (swap ..)), inside (h.trans_eq (rotate ..))⟩

private theorem reduce (x y z : ℝ) :
    objective x y z ≤ objective |x| |y| |z| := by
  have ha : |x+y+z| ≤ |x|+|y|+|z| := (abs_add_le ..).trans
    (add_le_add_left (abs_add_le ..) _)
  unfold objective g
  rw [sq_abs, sq_abs, sq_abs]
  exact sub_le_sub_left (exp_le_exp.mpr
    (neg_le_neg (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2))) _

/-- For any triple, including limits where some distance vanishes, the
Gaussian CHSH expression is bounded by (8/3) times 3 to the power −1/8. -/
theorem gaussian_bound (x y z : ℝ) :
    exp (-x^2) + exp (-y^2) + exp (-z^2) - exp (-(x+y+z)^2) ≤ ceiling := by
  change objective x y z ≤ _
  by_contra! h
  let I := Icc (-2:ℝ) 2
  let K := I ×ˢ I ×ˢ I
  let f : ℝ × ℝ × ℝ → ℝ := fun p => objective p.1 p.2.1 p.2.2
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : Continuous f := by unfold f objective g; fun_prop
  have mem {a b c} (hc : ceiling < objective a b c) : (a,b,c) ∈ K := by
    obtain ⟨u,v,w⟩ := control hc
    exact ⟨abs_le.mp u.le, abs_le.mp v.le, abs_le.mp w.le⟩
  obtain ⟨⟨a,b,c⟩,_,hh⟩ := hk.exists_isMaxOn ⟨_, mem h⟩ hf.continuousOn
  have max : ∀ p q r, (p,q,r) ∈ K → objective p q r ≤ objective |a| |b| |c| :=
    fun p q r hp => ((isMaxOn_iff.mp hh) _ hp).trans (reduce a b c)
  have ha := h.trans_le (max x y z (mem h))
  obtain ⟨ma,mb,mc⟩ := mem ha
  obtain ⟨ia,ib,ic⟩ := control ha
  have u := gradient (y := |b|) (z := |c|) ia (fun t ht => max _ _ _ ⟨ht,mb,mc⟩)
  have v := gradient (y := |a|) (z := |c|) ib (fun t ht => by
    rw [swap t, swap |b|]; exact max _ _ _ ⟨ma,ht,mc⟩)
  have w := gradient (y := |a|) (z := |b|) ic (fun t ht => by
    rw [← rotate _ _ t, ← rotate _ _ |c|]; exact max _ _ _ ⟨ma,mb,ht⟩)
  rw [add_comm |b| |a|] at v
  rw [show |c|+|a|+|b| = |a|+|b|+|c| by ring] at w
  exact ha.not_ge (stationary (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) u v w)

end
end PhyslibQuantumOptics.CV
