/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.Sources.ClauserHorne
import PhyslibQuantumOptics.LinearOptics.LossyBeamSplitter
import PhyslibQuantumMechanics.Nonlocality.BellPulses

/-!
# The full Bell table from a pair of two-mode photons

Each arm carries one photon in two modes. Each setting selects a lossless
beam splitter. Detection projects onto its two output ports, with port zero
designated positive. The joint probability is the squared amplitude of
the tensor product of the two unitaries acting on the input pair.

The construction `photons` uses any normalised pure pair state. It proves
the marginals are independent of the remote splitter. The later detector
channels act on these four outcomes without discarding any trial.
-/

namespace PhyslibQuantumOptics.Eberhard

open PhyslibQuantumMechanics.Bell Complex Matrix

noncomputable section

/-- Apply only Alice's unitary, with the second photon's input port fixed. -/
def first (ψ : PairState) (A : BeamSplitter) (i k : Fin 2) : ℂ :=
  ((A.U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ fun j => ψ (j, k)) i

/-- Apply only Bob's unitary, with the first photon's input port fixed. -/
def second (ψ : PairState) (B : BeamSplitter) (j k : Fin 2) : ℂ :=
  ((B.U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ fun i => ψ (k, i)) j

variable (ψ : PairState) (A B : BeamSplitter)

/-- Summing over Bob's two ports removes his unitary entirely. -/
theorem alice_marginal (i : Fin 2) :
    ∑ j, outProb A.U B.U ψ i j = ∑ k, normSq (first ψ A i k) := by
  rw [← B.normSq_mulVec (first ψ A i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold outProb
  congr 1
  simp only [first, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]
  ring

/-- Summing over Alice's two ports removes her unitary entirely. -/
theorem bob_marginal (j : Fin 2) :
    ∑ i, outProb A.U B.U ψ i j = ∑ k, normSq (second ψ B j k) := by
  rw [← A.normSq_mulVec (second ψ B j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold outProb
  congr 1
  simp only [second, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply]
  ring

/-- For any input pair the weight of all four outputs equals the input weight. -/
theorem photon_total :
    ∑ i, ∑ j, outProb A.U B.U ψ i j = ∑ ij, normSq (ψ ij) := by
  simp_rw [alice_marginal]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => A.normSq_mulVec (fun j => ψ (j, k))

/-- Port zero supplies the designated bit. -/
def port (a : Bool) : Fin 2 := if a then 0 else 1

private theorem sum_port (f : Fin 2 → ℝ) : ∑ a, f (port a) = ∑ i, f i := by
  simp [port, Fin.sum_univ_two]

/-- Projective measurement of a normalised pair. Both analysers may be
arbitrary functions of their own settings. -/
def photons (h : ∑ ij, normSq (ψ ij) = 1) (U V : Bool → BeamSplitter) : Law where
  cell x y a b := outProb (U x).U (V y).U ψ (port a) (port b)
  nonneg _ _ _ _ := normSq_nonneg _
  total x y := by
    simp_rw [sum_port]
    rw [sum_port (fun i => ∑ j, outProb (U x).U (V y).U ψ i j), photon_total, h]
  alice x := ∑ k, normSq (first ψ (U x) 0 k)
  bob y := ∑ k, normSq (second ψ (V y) 0 k)
  left x y := by
    rw [sum_port]
    exact alice_marginal ψ (U x) (V y) 0
  right x y := by
    rw [sum_port (fun i => outProb (U x).U (V y).U ψ i (port true))]
    exact bob_marginal ψ (U x) (V y) 0

end
end PhyslibQuantumOptics.Eberhard
