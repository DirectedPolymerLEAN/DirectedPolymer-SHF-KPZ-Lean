/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.CoarsePointwise.
Original source fingerprint: 47e6ca035f70d099a0684f205bb28422ca8a31fdb88bee0b089f53a0c22d545b.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.PhysicalPointwise
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.CoarseBlockPatterns
import Mathlib.Tactic

/-! Closed pointwise reduction of the original coarse partition. The total
position formula below is used only to represent the existing bounded times. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.RenewalComparison
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
public section

theorem exists_coarse_partition_pointwise_reduction :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m L : ℕ+) (I : Finset ℕ+), I ⊆ Finset.Icc 1 m →
      ∀ s : WalkSteps 3 (m.val * L.val),
      let J := I.map (Function.Embedding.subtype _)
      let B := fun j : J => Finset.Icc ((j.val - 1) * L.val + 1) (j.val * L.val)
      let y : ℕ → LatticeSite 3 := fun n r => ∑ j : Fin (m.val * L.val),
        if j.val < n ∧ (s j).1 = r then (if (s j).2 then (1 : ℤ) else -1) else 0
      let w : ℕ → ℕ → ℝ := fun i j =>
        simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
          (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
      walkPinningCoarsePartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
        (1 + 1 / (L : ℝ)) L s I ≤
        C0 ^ I.card * ∑ v : (j : J) → ↥((B j).powerset.filter Finset.Nonempty),
          if m.val * L.val ∈ Finset.univ.biUnion (fun j : J => (v j).val) then
            ∏ j : J,
              threeDimensionalRenewalGap
                ((v j).val.min' (Finset.mem_filter.mp (v j).property).2 -
                  (((Finset.univ.filter (fun i : J => i < j)).biUnion (fun i : J => (v i).val)).sup id)) *
              finiteChainWeight w ((v j).val.min' (Finset.mem_filter.mp (v j).property).2)
                ((v j).val.erase ((v j).val.min' (Finset.mem_filter.mp (v j).property).2))
          else 0 := by
  obtain ⟨C0, hC0, hpoint⟩ := exists_actual_physical_block_reduction
  refine ⟨C0, hC0, ?_⟩
  intro m L I hI s
  dsimp only
  let J := I.map (Function.Embedding.subtype _)
  let y : ℕ → LatticeSite 3 := fun n r => ∑ j : Fin (m.val * L.val),
    if j.val < n ∧ (s j).1 = r then (if (s j).2 then (1 : ℤ) else -1) else 0
  let w : ℕ → ℕ → ℝ := fun i j =>
    simpleWalkTransitionProbability (by decide : 0 < 3) (j - i) (y j - y i) /
      (walkCollisionGreenFunction (by decide : 0 < 3)).toReal
  let z : ℝ := 1 + 1 / (L : ℝ)
  have hy (n : ℕ) (hn : n ≤ m.val * L.val) :
      y n = walkPositionAt (by decide : 0 < 3) s n hn := rfl
  have hw (a b : ℕ) (hab : a < b) (hbN : b ≤ m.val * L.val) :
      z * w a b = (z / (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) *
        simpleWalkTransitionProbability (by decide : 0 < 3) (b - a)
          (walkPositionAt (by decide : 0 < 3) s b hbN -
            walkPositionAt (by decide : 0 < 3) s a (hab.le.trans hbN)) := by
    dsimp only [w]
    rw [hy b hbN, hy a (hab.le.trans hbN)]
    ring
  rw [coarse_partition_eq_block_patterns (by decide : 0 < 3) (by decide : 3 ≤ 3)
    m L I hI z s (fun a b => z * w a b) hw, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases ht : m.val * L.val ∈ Finset.univ.biUnion (fun j : J => (v j).val)
  · rw [ite_eq_left ht, ite_eq_left ht]
    have h := hpoint m.val L J (pnat_block_indices_map_subset m I hI) v y
    have hcard : J.card = I.card := Finset.card_map _
    rw [hcard] at h
    exact h
  · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
