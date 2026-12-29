/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.PartitionFunction.
Original source fingerprint: bca2fcac078c8a02bc134dd69d8a2a5cf2a5296a06f2f3a03cd060ff52f9920e.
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

@[expose] noncomputable def walkPinningPartitionFunction {d N : ℕ}
    (hd : 0 < d) (h : ℝ) (s : WalkSteps d N) : ℝ :=
  (∑ t : WalkSteps d N, Real.exp (h * (walkCollisionCount hd s t : ℝ))) /
    (2 * (d : ℝ)) ^ N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
