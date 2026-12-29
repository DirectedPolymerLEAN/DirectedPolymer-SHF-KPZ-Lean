/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.VisitedBlocks.
Original source fingerprint: 2c9f1fc29f34708c3b386ce8c4f7a4632a71a06e992552fed9fade85db6b8a45.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] def walkPinningVisitedBlocks {N : ℕ} (L : ℕ+)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : Finset ℕ+ :=
  A.image (fun k => (⟨(k.val - 1) / (L : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+))
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
