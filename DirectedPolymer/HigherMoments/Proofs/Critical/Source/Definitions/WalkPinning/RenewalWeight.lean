/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalWeight.
Original source fingerprint: b3719e5dbd6b3053163475822cf08a72a09f2378a146974563af7fade1234229.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TransitionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningRenewalWeight {d : ℕ}
    (hd : 0 < d) (z : ℝ) (N : ℕ) (x : LatticeSite d) : ℝ :=
  z * simpleWalkTransitionProbability hd N x / walkCollisionProbability hd N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
