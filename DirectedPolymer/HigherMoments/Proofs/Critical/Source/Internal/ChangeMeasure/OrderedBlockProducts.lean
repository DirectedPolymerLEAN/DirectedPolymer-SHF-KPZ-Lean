/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.OrderedBlockProducts.
Original source fingerprint: 3c83af96f8d348ad0d9a993d7bf8dbb97f83991ec649ae00230c0fd23566c711.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.OrderedBlockPredecessors
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.OrderedChains
import Mathlib.Tactic

/-!
# Finite-chain products with explicit preceding block exits

This consumes the root coordinator's exact ordinary OrderedChains theorem
(source SHA 3260e3c1178ef99c890fd9228a7d167caf123c09e69c6ab3ee6860a5b093d893).
The local first-mark decomposition reuses finiteChainWeight_insert_min from
RenewalComparison.FiniteChains. All weights may be signed.
-/

open scoped BigOperators Classical

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure

open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.RenewalComparison

public section

/-- A strictly ordered nonempty finite block family factors into its local
chain weights, starting each later block at the previous block's last mark. -/
theorem finiteChainWeight_ordered_fin_blocks {n : ℕ} (w : ℕ → ℕ → ℝ)
    (A : Fin (n + 1) → Finset ℕ) (hA : ∀ j, (A j).Nonempty)
    (horder : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) :
    finiteChainWeight w 0 (Finset.univ.biUnion A) =
      ∏ j, finiteChainWeight w
        (if j.val = 0 then 0 else
          (A ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).sup id) (A j) := by
  rw [finiteChainWeight_ordered_blocks w 0 Finset.univ A
    (fun i _ j _ hij => horder i j hij)]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.zero_max, ordered_block_previous_sup A hA horder j]

/-- Extracting each first actual mark retains the incoming crossing factor
and the complete remaining local chain, also for a singleton block. -/
theorem finiteChainWeight_ordered_fin_blocks_first {n : ℕ} (w : ℕ → ℕ → ℝ)
    (A : Fin (n + 1) → Finset ℕ) (hA : ∀ j, (A j).Nonempty)
    (horder : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) :
    finiteChainWeight w 0 (Finset.univ.biUnion A) =
      ∏ j, w
        (if j.val = 0 then 0 else
          (A ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).sup id)
        ((A j).min' (hA j)) *
          finiteChainWeight w ((A j).min' (hA j)) ((A j).erase ((A j).min' (hA j))) := by
  rw [finiteChainWeight_ordered_fin_blocks w A hA horder]
  apply Finset.prod_congr rfl
  intro j _
  have hbefore := ordered_block_previous_le_min A hA horder j
  have hrest : ∀ k ∈ (A j).erase ((A j).min' (hA j)), (A j).min' (hA j) < k := by
    intro k hk
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
    have hle := (A j).min'_le k hmem
    omega
  have hsplit := finiteChainWeight_insert_min w _ ((A j).min' (hA j))
    ((A j).erase ((A j).min' (hA j))) hbefore hrest
  rw [Finset.insert_erase ((A j).min'_mem (hA j))] at hsplit
  exact hsplit

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
