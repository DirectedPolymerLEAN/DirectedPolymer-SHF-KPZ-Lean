/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.ConstrainedPartitionFunction.
Original source fingerprint: cb05fb86f5d4f4fba31b63389bc4745d304bc315bfbffe15674f4bb5685b54a9.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.CollisionCount
public import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningConstrainedPartitionFunction {d N : ℕ}
    (hd : 0 < d) (h : ℝ) (s : WalkSteps d N) : ℝ :=
  (∑ t : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = walkPositionAt hd t N (le_refl N)
      then Real.exp (h * (walkCollisionCount hd s t : ℝ)) else 0) /
        (2 * (d : ℝ)) ^ N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
