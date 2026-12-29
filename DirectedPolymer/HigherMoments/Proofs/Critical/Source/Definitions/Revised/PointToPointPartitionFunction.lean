/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PointToPointPartitionFunction.
Original source fingerprint: 4cfc0cd99057296a9780183ff14b550073c59d6b151885de85a3e1254a8fd452.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.RevisedDefinitions
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def pointToPointPartitionFunction {d : ℕ} (hd : 0 < d)
    (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  (∑ s : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = x then polymerPathWeight hd β ω s else 0) /
      (2 * (d : ℝ)) ^ N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
