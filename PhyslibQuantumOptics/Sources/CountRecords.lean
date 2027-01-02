/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.JointWindows

/-!
# Any finite sequence of photon-count windows

## Overview

A complete record assigns a natural count to every window. Pass its
unnormalised state through each following gap before using it as the
input of the next window. The final gap has no effect on the probability.

## Key results

* `record_nonneg` and `record_law` give a probability law on all
  records, with no truncation of the possible counts.
* `record_first` ignores all windows after the first. In the other
  direction `record_tail` keeps the entire record after the first count.
* `record_pair` recovers the two-window measurement.
* `record_middle` merges the gaps around an ignored observation.

## Hypotheses

The initial state is positive and has trace one. Each window is a
count-indexed positive measurement. Each gap is a positive trace-preserving
map. All window and gap maps are specified in advance.
-/

namespace PhyslibQuantumOptics.Counting

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "Op" => M →L[ℂ] M

/-- Joint weight of a finite count record x, starting from ρ.
Gap i comes after counting window i. -/
def record : (k : ℕ) → (Fin k → Window ι) → (Fin k → Op) → M → (Fin k → ℕ) → ℝ
  | 0, _, _, ρ, _ => ρ.trace.re
  | k+1, A, G, ρ, x => record k (fun i => A i.succ) (fun i => G i.succ)
      (G 0 ((A 0).out (x 0) ρ)) (fun i => x i.succ)

/-- Nonnegative weight of every possible record. -/
theorem record_nonneg {k : ℕ} (A : Fin k → Window ι) (G : Fin k → Op)
    (hp : ∀ i {σ : M}, σ.PosSemidef → (G i σ).PosSemidef)
    {ρ : M} (hρ : ρ.PosSemidef) (x : Fin k → ℕ) :
    0 ≤ record k A G ρ x := by
  induction k generalizing ρ with
  | zero => exact hρ.trace_nonneg.1
  | succ k ih =>
    rw [record]
    exact ih _ _ (fun i => hp i.succ) (hp 0 ((A 0).positive _ hρ)) _

/-- The weights of all complete records sum to the initial weight,
including when the input itself is conditional on earlier counts. -/
theorem hasSum_record {k : ℕ} (A : Fin k → Window ι) (G : Fin k → Op)
    (hp : ∀ i {σ : M}, σ.PosSemidef → (G i σ).PosSemidef)
    (htr : ∀ i (σ : M), (G i σ).trace = σ.trace)
    {ρ : M} (hρ : ρ.PosSemidef) :
    HasSum (record k A G ρ) ρ.trace.re := by
  induction k generalizing ρ with
  | zero => simp [record]
  | succ k ih =>
    apply (Fin.consEquiv (n := k) (fun _ => ℕ)).hasSum_iff.mp
    refine hasSum_rows (fun p => record_nonneg A G hp hρ _) ?_ ((A 0).hasSum_prob ρ)
    intro n
    have h := ih (fun i => A i.succ) (fun i => G i.succ)
      (fun i => hp i.succ) (fun i => htr i.succ) (hp 0 ((A 0).positive n hρ))
    rw [htr] at h
    apply h.congr_fun
    intro xs
    simp only [Function.comp_apply, Fin.consEquiv_apply, record, Fin.cons_zero, Fin.cons_succ]

/-- The full array of recorded counts has a normalised probability
distribution for each positive trace-one input. -/
theorem record_law {k : ℕ} (A : Fin k → Window ι) (G : Fin k → Op)
    (hp : ∀ i {σ : M}, σ.PosSemidef → (G i σ).PosSemidef)
    (htr : ∀ i (σ : M), (G i σ).trace = σ.trace)
    {ρ : M} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    (∀ x, 0 ≤ record k A G ρ x) ∧ HasSum (record k A G ρ) 1 :=
  ⟨record_nonneg A G hp hρ, by simpa [h1] using hasSum_record A G hp htr hρ⟩

/-- Summing all continuations recovers the first observation. -/
theorem record_first {k : ℕ} (A : Fin (k+1) → Window ι) (G : Fin (k+1) → Op)
    (hp : ∀ i {σ : M}, σ.PosSemidef → (G i σ).PosSemidef)
    (htr : ∀ i (σ : M), (G i σ).trace = σ.trace)
    {ρ : M} (hρ : ρ.PosSemidef) (n : ℕ) :
    HasSum (fun x : Fin k → ℕ => record (k+1) A G ρ (Fin.cons n x)) ((A 0).prob ρ n) := by
  have h := hasSum_record (fun i : Fin k => A i.succ) (fun i => G i.succ)
    (fun i => hp i.succ) (fun i => htr i.succ) (hp 0 ((A 0).positive n hρ))
  rw [htr] at h
  apply h.congr_fun
  intro x
  simp only [record, Fin.cons_zero, Fin.cons_succ]

/-- The weighted state after all outcomes, including the final gap.
It can be passed directly into another sequence of observations. -/
def recordMap : (k : ℕ) → (Fin k → Window ι) → (Fin k → Op) → (Fin k → ℕ) → Op
  | 0, _, _, _ => 1
  | k+1, A, G, x => recordMap k (fun i => A i.succ) (fun i => G i.succ)
      (fun i => x i.succ) * (G 0 * (A 0).out (x 0))

/-- The probability of a record is the real trace of its weighted state. -/
theorem record_trace {k : ℕ} (A : Fin k → Window ι) (G : Fin k → Op) (ρ : M)
    (x : Fin k → ℕ) :
    record k A G ρ x = (recordMap k A G x ρ).trace.re := by
  induction k generalizing ρ with
  | zero => rfl
  | succ k ih => rw [record, recordMap, mul_apply_eq_comp, mul_apply_eq_comp, ih]

/-- Sum over the first count while keeping every later outcome fixed.
The remaining record starts from the unconditional state after the first gap. -/
theorem record_tail {k : ℕ} (A : Fin (k+1) → Window ι) (G : Fin (k+1) → Op)
    (ρ : M) (x : Fin k → ℕ) :
    HasSum (fun n => record (k+1) A G ρ (Fin.cons n x))
      (record k (fun i => A i.succ) (fun i => G i.succ) (G 0 ((A 0).total ρ)) x) := by
  let F := recordMap k (fun i => A i.succ) (fun i => G i.succ) x
  simp only [record, Fin.cons_zero, Fin.cons_succ]
  simp_rw [record_trace]
  exact ((((A 0).hasSum_out ρ).mapL (G 0)).mapL F).mapL (weight ι)

/-- The record construction with two windows and one internal gap agrees
with the pair distribution. Take the final gap to be the identity. -/
theorem record_pair (A B : Window ι) (gap : Op) (ρ : M) (n m : ℕ) :
    record 2 ![A,B] ![gap,1] ρ ![n,m] = joint A B gap ρ n m := by
  rfl

/-- Ignoring the count in the middle of three records replaces its
measurement by the full evolution between the two gaps. -/
theorem record_middle (A B C : Window ι) (G H : Op) (ρ : M) (n m : ℕ) :
    HasSum (fun j => record 3 ![A,B,C] ![G,H,1] ρ ![n,j,m])
      (joint A C (H * B.total * G) ρ n m) :=
  joint_second B C H (G (A.out n ρ)) m

end
end PhyslibQuantumOptics.Counting
