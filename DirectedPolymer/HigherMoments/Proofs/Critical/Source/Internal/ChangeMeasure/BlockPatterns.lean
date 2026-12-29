/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.BlockPatterns.
Original source fingerprint: 9f9ec59bbc7da937766cdd003e476934320262cf368a8e8af00f826994e54e37.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.BlockPatternFibres
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.BlockPatternArithmetic

/-! Exact physical-block partition for arbitrary signed summands. The terminal
mark is carried by its literal indicator, never by last-block membership. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
public section

/-- The family coordinates are nonempty subsets of their physical blocks.
Their union is the global pattern, and intersection with each block is inverse. -/
theorem sum_physical_block_patterns (m : ℕ) (L : ℕ+) (I : Finset ℕ)
    (hI : I⊆Finset.Icc 1 m) (f : Finset ℕ → ℝ) :
    let B := fun j:I => Finset.Icc ((j.val-1)*L.val+1) (j.val*L.val)
    (∑A∈(Finset.Icc 1 (m*L.val)).powerset,
      if A.image (fun k=>(k-1)/L.val+1)=I then f A else 0)=
    ∑v:((j:I) → ↥((B j).powerset.filter Finset.Nonempty)),
      f (Finset.univ.biUnion (fun j:I=>(v j).val)) := by
  dsimp only
  apply sum_patterns_by_nonempty_fibres
  intro j
  exact physical_block_eq_fibre m j.val L (Finset.mem_Icc.mp (hI j.property)).2

/-- Explicit downstream substitution preserving the mark at mL, including
when a visited terminal block has earlier marks but its final mark is absent. -/
theorem sum_physical_block_patterns_terminal (m : ℕ) (L : ℕ+) (I : Finset ℕ)
    (hI : I⊆Finset.Icc 1 m) (f : Finset ℕ → ℝ) :
    let B := fun j:I => Finset.Icc ((j.val-1)*L.val+1) (j.val*L.val)
    (∑A∈(Finset.Icc 1 (m*L.val)).powerset,
      if A.image (fun k=>(k-1)/L.val+1)=I then
        (if m*L.val∈A then f A else 0) else 0)=
    ∑v:((j:I) → ↥((B j).powerset.filter Finset.Nonempty)),
      if m*L.val∈Finset.univ.biUnion (fun j:I=>(v j).val) then
        f (Finset.univ.biUnion (fun j:I=>(v j).val)) else 0 := by
  exact sum_physical_block_patterns m L I hI (fun A=>if m*L.val∈A then f A else 0)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
