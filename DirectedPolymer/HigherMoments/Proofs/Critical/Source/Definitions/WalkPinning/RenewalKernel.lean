/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalKernel.
Original source fingerprint: 6f988787e9e10628c34942437fbbc7bb2126fab415163f2e8a67e49fce564bc3.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningRenewalKernel {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (n : ℕ+) : ℝ :=
  walkCollisionProbability hd (n : ℕ) / (walkCollisionGreenFunction hd).toReal

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
