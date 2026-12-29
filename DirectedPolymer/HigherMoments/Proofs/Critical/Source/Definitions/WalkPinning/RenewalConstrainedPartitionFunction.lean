/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalConstrainedPartitionFunction.
Original source fingerprint: 379e6b0cc7ee6dd0c4638649b388f4e8e7bcb6131b2abe08e5f88eb1b1b85221.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.MarkedWeight

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningRenewalConstrainedPartitionFunction {d N : ℕ}
    (hd : 0 < d) (hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N then walkPinningMarkedWeight hd hd3 z s A else 0
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
