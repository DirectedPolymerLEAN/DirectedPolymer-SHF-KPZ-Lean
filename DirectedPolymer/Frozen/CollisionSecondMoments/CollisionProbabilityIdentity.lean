-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.CollisionSecondMoments.Providers.CollisionProbabilityIdentity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    ∑' z : LatticeSite d,
      (referenceWalkTransitionProbability p 0 n (Nat.zero_le n) 0 z) ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CollisionSecondMoments.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
