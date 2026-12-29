/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ClauserHorne

/-!
# Bell trials with local time tags

Give every herald a common index before choosing the settings. Each station
checks its own designated detector inside a gate for this index. No click
scores false and one or more clicks score true. No trial is lost.

* `Gates.unique` and `Gates.click_iff_origin` certify unambiguous assignment
  for separated gates when every candidate tag has a bounded time error.
* `Gates.local_bound` permits arbitrary local tag lists, including misses
  and multiple detections. A common selection weight can include a herald
  determined before the settings.
* `Trap.postselection` and `Trap.coincidence` give two local models in
  which the accepted sample wins every CHSH game. Every setting pair
  has the same retention rate and the retained bits are locally uniform.

The clock bounds are conditions on the experiment. Even a wide gate with
well separated neighbours cannot justify subsequently conditioning on the
presence of both clicks or on the difference of their time tags.
-/

namespace PhyslibQuantumOptics.BellTiming

noncomputable section

/-- A sequence of closed gates. The strict gap excludes overlap at the endpoints. -/
structure Gates where
  /-- Nominal detection time, which can include a known propagation delay. -/
  centre : ℕ → ℝ
  /-- Half-width of every gate. -/
  width : ℝ
  /-- The nominal arrival falls in its gate. -/
  nonneg : 0 ≤ width
  /-- Two different gates are separated by a positive gap. -/
  apart : ∀ i j, i ≠ j → 2 * width < |centre i - centre j|

namespace Gates

/-- A pulse train whose period exceeds the full gate width. -/
def periodic (start period width : ℝ) (hw : 0 ≤ width) (hp : 2 * width < period) : Gates where
  centre n := start + (n : ℝ) * period
  width := width
  nonneg := hw
  apart := by
    intro i j h
    have hstep : ∀ m n : ℕ, m < n →
        2 * width < start + (n : ℝ) * period - (start + (m : ℝ) * period) := by
      intro m n hmn
      have hm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ period by linarith)]
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [abs_sub_comm]
      exact (hstep i j h').trans_le (le_abs_self _)
    · exact (hstep j i h').trans_le (le_abs_self _)

variable (G : Gates)

/-- A time stamp can belong to at most one trial. -/
theorem unique {t : ℝ} {i j : ℕ} (hi : |t - G.centre i| ≤ G.width)
    (hj : |t - G.centre j| ≤ G.width) : i = j := by
  by_contra h
  have hgap := G.apart i j h
  have ht := abs_sub_le (G.centre i) t (G.centre j)
  rw [abs_sub_comm (G.centre i) t] at ht
  linarith

/-- Local threshold detector. The list contains the time tags from the
designated output only. A click at another output has no veto power. -/
def click (n : ℕ) (tags : List ℝ) : Bool :=
  tags.any fun t => decide (|t - G.centre n| ≤ G.width)

/-- Every gated click, including a background click, counts. -/
theorem click_iff (n : ℕ) (tags : List ℝ) :
    G.click n tags = true ↔ ∃ t ∈ tags, |t - G.centre n| ≤ G.width := by
  simp [click]

/-- A missed trial is retained with output false. -/
@[simp] theorem click_nil (n : ℕ) : G.click n [] = false := rfl

/-- The station takes the logical OR of all detections. In particular
two clicks in the same gate have the same bit as one. -/
theorem click_append (n : ℕ) (xs ys : List ℝ) :
    G.click n (xs ++ ys) = (G.click n xs || G.click n ys) := by
  simp [click]

/-- If the tag error relative to the generating trial is within the
budget, the detector reports exactly the trials with a designated tag. -/
theorem click_iff_origin (n : ℕ) (tags : List ℝ) (origin : ℝ → ℕ)
    (h : ∀ t ∈ tags, |t - G.centre (origin t)| ≤ G.width) :
    G.click n tags = true ↔ ∃ t ∈ tags, origin t = n := by
  rw [click_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, G.unique (h t ht) he⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, h t ht⟩

/-- A station's positive bit as a real indicator. -/
def indicator (n : ℕ) (tags : List ℝ) : ℝ := if G.click n tags then 1 else 0

/-- For two local lists, take the signed sum of coincidences minus
the two singles. Both stations use the same pre-assigned trial number. -/
def score (H : Gates) (n : ℕ) (A B : Bool → List ℝ) : ℝ :=
  let a x := G.indicator n (A x)
  let b y := H.indicator n (B y)
  a false * b false + a false * b true + a true * b false -
    a true * b true - a false - b false

/-- A nonnegative weight applied before the settings preserves the local
bound even if it varies with the hidden state. Each station can use its own
clock, gate widths and arbitrarily setting-dependent tags. Normalising by
a positive total herald weight therefore preserves the bound too. -/
theorem local_bound (H : Gates) (n : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (A B : ι → Bool → List ℝ) :
    ∑ i, w i * G.score H n (A i) (B i) ≤ 0 := by
  have hc (J : Gates) (tags : List ℝ) : J.indicator n tags ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split <;> simp
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) ?_
  simp only [score]
  linarith [Eberhard.Law.point_ch (hc G (A i false)) (hc G (A i true))
    (hc H (B i false)) (hc H (B i true))]

/-- With centres spaced by ten ticks and width two, tags at either edge
of the second gate count once. Neither can count in the first gate. -/
theorem example_gates :
    let G := periodic 5 10 2 (by norm_num) (by norm_num)
    G.click 1 [13, 17] = true ∧ G.click 0 [13, 17] = false := by
  simp [click, periodic]
  norm_num

end Gates

/-! ## Two postselection traps -/

namespace Trap

/-- Four uniform independent hidden bits. The first two specify the one
losing setting pair, the third flips both outputs, and the fourth selects
which detector may miss. -/
abbrev Plan := (Bool × Bool) × Bool × Bool

/-- Alice's predetermined output, using only her own setting. -/
def alice (p : Plan) (x : Bool) : Bool := (x && !p.1.2) ^^ p.2.1

/-- Bob's predetermined output, using only his own setting. -/
def bob (p : Plan) (y : Bool) : Bool :=
  (y && !p.1.1) ^^ (!p.1.1 && !p.1.2) ^^ p.2.1

/-- The output product fails precisely at the designated losing pair. -/
theorem loss_iff (p : Plan) (x y : Bool) :
    (alice p x ^^ bob p y) ≠ (x && y) ↔ (x, y) = p.1 := by
  revert p x y
  decide

/-- In the detection example, one station may fail to fire at its local
setting in the losing pair. -/
def firesA (p : Plan) (x : Bool) : Bool := p.2.2 || x != p.1.1

/-- If Alice is guaranteed to fire at both settings, Bob may miss. -/
def firesB (p : Plan) (y : Bool) : Bool := !p.2.2 || y != p.1.2

/-- Keep only double detections. -/
def detected (p : Plan) (x y : Bool) : Bool := firesA p x && firesB p y

/-- In the time example every trial fires, with an early or central tag. -/
def timeA (p : Plan) (x : Bool) : ℕ := if x == p.1.1 then 0 else 1

/-- Bob produces a late or central tag. -/
def timeB (p : Plan) (y : Bool) : ℕ := if y == p.1.2 then 2 else 1

/-- Keep tags separated by at most one clock tick. -/
def coincident (p : Plan) (x y : Bool) : Bool :=
  decide (timeA p x ≤ timeB p y + 1 ∧ timeB p y ≤ timeA p x + 1)

/-- The timing cut removes exactly the losses. -/
theorem coincident_iff (p : Plan) (x y : Bool) :
    coincident p x y = true ↔ (alice p x ^^ bob p y) = (x && y) := by
  revert p x y
  decide

/-- Number of the sixteen equally likely plans accepted at this setting pair
and producing these outputs. -/
def count (keep : Plan → Bool → Bool → Bool) (x y a b : Bool) : ℕ :=
  ∑ p : Plan, if keep p x y && (alice p x == a) && (bob p y == b) then 1 else 0

/-- Total number accepted among the sixteen plans. -/
def accepted (keep : Plan → Bool → Bool → Bool) (x y : Bool) : ℕ :=
  ∑ a, ∑ b, count keep x y a b

/-- Raw trials have win probability 12/16. Neither bit reveals
the remote setting. -/
theorem unselected (x y a b : Bool) :
    count (fun _ _ _ => true) x y a b =
      if (a ^^ b) == (x && y) then 6 else 2 := by
  revert x y a b
  decide

/-- Either detector has apparent efficiency 3/4 at each setting. -/
theorem singles (x y : Bool) :
    (∑ p : Plan, if firesA p x then 1 else 0 : ℕ) = 12 ∧
    (∑ p : Plan, if firesB p y then 1 else 0 : ℕ) = 12 := by
  revert x y
  decide

/-- The observed output law after discarding rejected trials. -/
def conditional (keep : Plan → Bool → Bool → Bool) (x y a b : Bool) : ℝ :=
  (count keep x y a b : ℝ) / accepted keep x y

/-- Each winning pair of outputs has conditional probability one half.
The two losing pairs have zero probability. -/
def perfect : Eberhard.Law where
  cell x y a b := if (a ^^ b) == (x && y) then 1 / 2 else 0
  nonneg _ _ _ _ := by split <;> norm_num
  total x y := by cases x <;> cases y <;> norm_num
  alice _ := 1 / 2
  bob _ := 1 / 2
  left x y := by cases x <;> cases y <;> norm_num
  right x y := by cases x <;> cases y <;> norm_num

/-- The conditional table wins every game, violating the local bound
despite uniform single-station marginals. -/
theorem perfect_win : perfect.winProb = 1 ∧ ¬perfect.IsLocal := by
  have hw : perfect.winProb = 1 := by
    rw [Eberhard.Law.winProb_eq, Eberhard.Law.ch_eq]
    norm_num [perfect]
  exact ⟨hw, fun h => by linarith [perfect.local_win h]⟩

private theorem retained (keep : Plan → Bool → Bool → Bool) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ x y a b, count keep x y a b = if (a ^^ b) == (x && y) then m else 0)
    (x y : Bool) : accepted keep x y = 2 * m ∧
      ∀ a b, conditional keep x y a b = perfect.cell x y a b := by
  have hn : accepted keep x y = 2 * m := by
    cases x <;> cases y <;> simp [accepted, h, two_mul]
  refine ⟨hn, fun a b => ?_⟩
  rw [conditional, hn, h]
  simp only [perfect]
  split
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    push_cast
    field_simp
  · simp

/-- Double-detection postselection retains 8/16 at every setting
and gives the perfect table from strictly local lists of answers. -/
theorem postselection (x y : Bool) :
    accepted detected x y = 8 ∧
    ∀ a b, conditional detected x y a b = perfect.cell x y a b := by
  exact retained detected 4 (by decide) (by decide) x y

/-- A coincidence window retains 12/16 at every setting and produces
the very same perfect table without a single missed detection. -/
theorem coincidence (x y : Bool) :
    accepted coincident x y = 12 ∧
    ∀ a b, conditional coincident x y a b = perfect.cell x y a b := by
  exact retained coincident 6 (by decide) (by decide) x y

end Trap

end
end PhyslibQuantumOptics.BellTiming
