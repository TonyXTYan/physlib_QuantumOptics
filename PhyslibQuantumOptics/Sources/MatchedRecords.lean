/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.QuietWindows
import PhyslibQuantumOptics.Sources.CountMoments

/-!
# Matched count rates with different probabilities of silence

## Overview

The two examples of `QuietWindows` have exactly the same expected
number of records in each live interval. These means are sums over the
joint count distributions. The recorded rate is η times the bright
rate plus b. Using the total decay rate in place of the bright rate
would count transitions into the dark level.

## Key results

* `pair_means` computes both means for a stationary state, including
  arbitrary unobserved gaps, loss and background.
* `matched_records` gives two probability laws with both means equal
  to 27/10 and separated probabilities of an empty record.

## Hypotheses

The two gates of each record use the same drive. Each source starts
in its own stationary state. The examples are specific models of the
bright and dark transitions. They do not identify a unique cause of
silence for a general source.
-/

namespace PhyslibQuantumOptics.Detector
open Matrix NormedSpace PhyslibQuantumMechanics.Lindblad
  PhyslibQuantumMechanics.AtomicPhysics Counting
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

/-- A probability on ordered count pairs with specified first moments. -/
structure PairMeans (P : ℕ → ℕ → ℝ) (x y : ℝ) : Prop where
  /-- Nonnegative point probabilities. -/
  nonneg : ∀ n m, 0 ≤ P n m
  /-- All outcomes are retained. -/
  total : HasSum (fun p : ℕ × ℕ => P p.1 p.2) 1
  /-- First-gate mean from the joint distribution. -/
  first : HasSum (fun p : ℕ × ℕ => P p.1 p.2 * p.1) x
  /-- Second-gate mean from the same distribution. -/
  second : HasSum (fun p : ℕ × ℕ => P p.1 p.2 * p.2) y

/-- The probability of an empty pair lies in the unit interval. -/
theorem PairMeans.empty {P : ℕ → ℕ → ℝ} {x y : ℝ} (h : PairMeans P x y) :
    P 0 0 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.nonneg 0 0, by
    have e := h.total.summable.le_tsum (0,0) (fun p _ => h.nonneg p.1 p.2)
    rw [h.total.tsum_eq] at e
    exact e⟩

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "M" => Matrix ι ι ℂ

/-- The joint law and its first moments for any stationary finite atom. -/
theorem pair_means {H : M} (J : κ → M) (a : κ) {η b T G U : ℝ}
    (hH : H.IsHermitian) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
    {ρ : M} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1)
    (hf : ∀ t : ℝ, evolve H J t ρ = ρ) :
    PairMeans (pair H J a η b T G U ρ)
      (countedRate J a η b ρ * T) (countedRate J a η b ρ * U) := by
  let A := countWindow J a hH hη hb hT
  let B := countWindow J a hH hη hb hU
  let F := evolve H J G
  obtain ⟨hp, hs⟩ := joint_law A B F
    (fun {_} hσ => posSemidef_evolve hH J hG hσ)
    (trace_evolve_of_matrix H J G) hρ h1
  have hw {t : ℝ} (ht : 0 ≤ t) :
      HasSum (fun n : ℕ => (countWindow J a hH hη hb ht).prob ρ n * n)
        (countedRate J a η b ρ * t) := by
    rw [← mass_registered]
    exact stationary_mean (silent H J a η b) (registered J a η b) ht
      (fun u _ σ => by rw [split]; exact trace_evolve_of_matrix H J u σ)
      (ρ := ρ) (fun u _ => by rw [split]; exact hf u)
  refine ⟨hp, hs, ?_, ?_⟩
  · change HasSum (fun p : ℕ × ℕ => joint A B F ρ p.1 p.2 * p.1) _
    exact hasSum_rows (fun p => mul_nonneg (hp _ _) (Nat.cast_nonneg _))
      (fun n => (joint_first A B F ρ (trace_evolve_of_matrix _ _ _) n).mul_right (n : ℝ))
      (hw hT)
  · have hg : F (A.total ρ) = ρ := by
      unfold F A
      rw [countWindow_total, hf, hf]
    have hrow (m : ℕ) :
        HasSum (fun n => joint A B F ρ n m * m) (B.prob ρ m * m) := by
      have h := joint_second A B F ρ m
      rw [hg] at h
      exact h.mul_right (m : ℝ)
    change HasSum (fun p : ℕ × ℕ => joint A B F ρ p.1 p.2 * p.2) _
    rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff]
    exact hasSum_rows (fun p => mul_nonneg (hp _ _) (Nat.cast_nonneg _))
      hrow (hw hU)

private theorem calibrated {H : M} (J : κ → M) (a : κ)
    (hH : H.IsHermitian) {ρ : M} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1)
    (hf : ∀ t : ℝ, evolve H J t ρ = ρ) (hr : mass (J a * ρ * (J a)ᴴ) = 1/4) :
    PairMeans (pair H J a (1/2) (1/100) 20 10 20 ρ) (27/10) (27/10) := by
  have e : countedRate J a (1/2) (1/100) ρ * 20 = 27/10 := by
    rw [countedRate, hr, mass, h1, Complex.one_re]
    norm_num
  have h := pair_means J a hH (by norm_num : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1)
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (0:ℝ) ≤ 20)
    (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (0:ℝ) ≤ 20) hρ h1 hf
  rw [e] at h
  exact h

private theorem bright_identity (Γ β κ : ℝ) (ρ : Shelving.Mat) :
    mass (Shelving.jumps Γ β κ 0 * ρ * (Shelving.jumps Γ β κ 0)ᴴ) =
      Shelving.brightRate Γ β ρ := by
  rw [show Shelving.jumps Γ β κ 0 = Shelving.jumps Γ β 0 0 by rfl]
  rfl

/-- Each gate of the two-level reference has mean 27/10. -/
theorem ordinary_means : PairMeans (ordinary (-1/2)) (27/10) (27/10) := by
  unfold ordinary
  refine calibrated (decay 1) () (drive_hermitian (-1/2) 1)
    (stationary_posSemidef zero_lt_one (-1/2) 1) (stationary_trace 1 (-1/2) 1)
    (stationary_fixed zero_lt_one (-1/2) 1) ?_
  change jumpRate 1 (stationary 1 (-1/2) 1) = 1/4
  rw [stationary_rate zero_lt_one]
  norm_num

/-- Each gate of the shelving source has mean 27/10 at the matched drive. -/
theorem shelved_means {Ω : ℝ} (hΩ : Ω^2 = 25/12) :
    PairMeans (shelved Ω) (27/10) (27/10) := by
  have hb : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hk : (0:ℝ) < 1/100 := by norm_num
  unfold shelved
  refine calibrated (Shelving.jumps 1 (1/100) (1/100)) 0
    (Shelving.drive_hermitian (-1/2) Ω)
    (Shelving.stationary_posSemidef zero_lt_one hb hk (-1/2) Ω)
    (Shelving.stationary_trace 1 (-1/2) Ω (1/100) (1/100))
    (Shelving.stationary_fixed zero_lt_one hb hk (-1/2) Ω) ?_
  rw [bright_identity]
  exact (Shelving.benchmark hΩ).1

/-- At the nominal detuning both stationary sources give exactly 2.7
counts per gate. A pair without either a photon record or a background
count is more than seven times as likely for the shelving source. -/
theorem matched_records {Ω : ℝ} (hΩ : Ω^2 = 25/12) :
    PairMeans (ordinary (-1/2)) (27/10) (27/10) ∧
    PairMeans (shelved Ω) (27/10) (27/10) ∧
    ordinary (-1/2) 0 0 < 13/1000 ∧ 513/5000 < shelved Ω 0 0 :=
  ⟨ordinary_means, shelved_means hΩ, ordinary_quiet (by norm_num), shelved_quiet hΩ⟩

end
end PhyslibQuantumOptics.Detector
