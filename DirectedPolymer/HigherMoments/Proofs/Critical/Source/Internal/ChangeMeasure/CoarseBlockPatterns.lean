/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.CoarseBlockPatterns.
Original source fingerprint: aa5f336032c7531494704b23bce78f495c1a9d550feede32baea55fd677e376c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.AbsolutePatterns
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.BlockPatterns

/-! Literal nonempty physical-block families for the actual coarse partition
and the frozen renewal block probability. The terminal mark remains explicit. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open RenewalComparison
public section

theorem pnat_block_indices_map_subset (m : ℕ+) (I : Finset ℕ+)
    (hI : I⊆Finset.Icc 1 m) :
    I.map (Function.Embedding.subtype _)⊆Finset.Icc 1 m.val := by
  intro k hk
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hk
  exact Finset.mem_Icc.mpr ⟨j.property,(Finset.mem_Icc.mp (hI hj)).2⟩

theorem coarse_partition_eq_block_patterns {d : ℕ} (hd : 0<d) (hd3 : 3≤d)
    (m L : ℕ+) (I : Finset ℕ+) (hI : I⊆Finset.Icc 1 m)
    (z : ℝ) (s : WalkSteps d (m.val*L.val)) (w : ℕ → ℕ → ℝ)
    (hW : ∀ (a b : ℕ) (hab : a<b) (hbN : b≤m.val*L.val),
      w a b=(z/(walkCollisionGreenFunction hd).toReal)*
        simpleWalkTransitionProbability hd (b-a)
          (walkPositionAt hd s b hbN-walkPositionAt hd s a (hab.le.trans hbN))) :
    let J := I.map (Function.Embedding.subtype _)
    let B := fun j:J=>Finset.Icc ((j.val-1)*L.val+1) (j.val*L.val)
    walkPinningCoarsePartitionFunction hd hd3 z L s I=
      ∑ v:((j:J)→↥((B j).powerset.filter Finset.Nonempty)),
        if m.val*L.val∈Finset.univ.biUnion (fun j:J=>(v j).val) then
          finiteChainWeight w 0 (Finset.univ.biUnion (fun j:J=>(v j).val)) else 0 := by
  dsimp only
  rw [coarse_partition_eq_absolute_patterns hd hd3 (Nat.mul_pos m.pos L.pos) z L s I w hW]
  exact sum_physical_block_patterns_terminal m.val L
    (I.map (Function.Embedding.subtype _)) (pnat_block_indices_map_subset m I hI)
    (finiteChainWeight w 0)

theorem renewal_block_probability_eq_block_patterns {d : ℕ} (hd : 0<d) (hd3 : 3≤d)
    (m L : ℕ+) (I : Finset ℕ+) (hI : I⊆Finset.Icc 1 m) :
    let J := I.map (Function.Embedding.subtype _)
    let B := fun j:J=>Finset.Icc ((j.val-1)*L.val+1) (j.val*L.val)
    walkPinningRenewalBlockProbability hd hd3 (m.val*L.val) L I=
      ∑ v:((j:J)→↥((B j).powerset.filter Finset.Nonempty)),
        if m.val*L.val∈Finset.univ.biUnion (fun j:J=>(v j).val) then
          finiteChainWeight
            (fun a b=>walkCollisionProbability hd (b-a)/(walkCollisionGreenFunction hd).toReal)
            0 (Finset.univ.biUnion (fun j:J=>(v j).val)) else 0 := by
  dsimp only
  rw [renewal_block_probability_eq_absolute_patterns hd hd3 (m.val*L.val)
    (Nat.mul_pos m.pos L.pos) L I]
  exact sum_physical_block_patterns_terminal m.val L
    (I.map (Function.Embedding.subtype _)) (pnat_block_indices_map_subset m I hI)
    (finiteChainWeight
      (fun a b=>walkCollisionProbability hd (b-a)/(walkCollisionGreenFunction hd).toReal) 0)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
