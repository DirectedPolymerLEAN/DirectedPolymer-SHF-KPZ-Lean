/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionGreenFunction.
Original source fingerprint: 975f8de2a53a82a56906ae5e0e3817f12bdb3c1da6f2a2b54ff4eea207f2132e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkCollisionGreenFunction {d : ℕ} (hd : 0 < d) : ℝ≥0∞ :=
  ∑' j : ℕ+, ENNReal.ofReal (walkCollisionProbability hd (j : ℕ))

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
