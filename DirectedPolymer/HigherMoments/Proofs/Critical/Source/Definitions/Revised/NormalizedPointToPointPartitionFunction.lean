/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunction.
Original source fingerprint: 910db4fbeb9ecf09ed99a1987eec3e5e873927c611836747cc8cd0fc5de6a138.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.RevisedDefinitions
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PointToPointPartitionFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def normalizedPointToPointPartitionFunction {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (_hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
    pointToPointPartitionFunction hd β ω N x

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
