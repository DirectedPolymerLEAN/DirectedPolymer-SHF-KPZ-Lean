/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.CoarsePartitionFunction.
Original source fingerprint: ac4de83fcb17da3dae07ff52c410e8590e4f6672b0dfe4aae04cd5c1a676baa3.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.MarkedWeight
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.VisitedBlocks

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningCoarsePartitionFunction {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (L : ℕ+)
    (s : WalkSteps d N) (I : Finset ℕ+) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I
      then walkPinningMarkedWeight hd hd3 z s A else 0
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
