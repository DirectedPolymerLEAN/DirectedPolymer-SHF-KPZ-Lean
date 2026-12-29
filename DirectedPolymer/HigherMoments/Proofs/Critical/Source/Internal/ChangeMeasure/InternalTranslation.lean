/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.InternalTranslation.
Original source fingerprint: 4ed4c792cde3b4fb81c0e7ba1de47c936d77ff99caedbb0bcdd4fb9fd47cce24.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.StraddlingShift

/-! Translate both endpoints and every strict internal mark by the same
physical time offset. Equal endpoints retain the empty-chain weight one. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.RenewalComparison
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
public section

theorem map_open_interval_add (c a b : ℕ) :
    (Finset.Ioo a b).map (addLeftEmbedding c) = Finset.Ioo (c + a) (c + b) := by
  ext k
  simp only [Finset.mem_map, addLeftEmbedding_apply, Finset.mem_Ioo]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hk
    refine ⟨k - c, ?_, ?_⟩ <;> omega

theorem internal_chain_sum_add (w : ℕ → ℕ → ℝ) (c a b : ℕ) :
    (∑ B ∈ (Finset.Ioo (c + a) (c + b)).powerset,
      if c + a = c + b then 1 else finiteChainWeight w (c + a) (insert (c + b) B)) =
      ∑ B ∈ (Finset.Ioo a b).powerset,
        if a = b then 1 else finiteChainWeight (fun i j => w (c + i) (c + j)) a (insert b B) := by
  rw [← map_open_interval_add, sum_powerset_map]
  apply Finset.sum_congr rfl
  intro B _
  by_cases heq : a = b
  · simp only [heq, ite_true]
  · have hne : c + a ≠ c + b := fun h => heq (Nat.add_left_cancel h)
    rw [ite_eq_right hne, ite_eq_right heq]
    have hm : insert (c + b) (B.map (addLeftEmbedding c)) =
        (insert b B).map (addLeftEmbedding c) := by
      rw [Finset.map_insert]
      rfl
    rw [hm, finiteChainWeight_add]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
