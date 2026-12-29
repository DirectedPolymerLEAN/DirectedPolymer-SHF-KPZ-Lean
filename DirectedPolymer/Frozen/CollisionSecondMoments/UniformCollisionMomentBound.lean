-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.CollisionSecondMoments.Providers.UniformCollisionMomentBound

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem referenceWalk_collision_moment_le_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞)
  (hSmall : χ * referenceWalkCollisionGreenFunction p < 1) (n : ℕ),
  (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b *
      (1 + χ) ^ pathCollisionLocalTime n a b) ≤
    (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CollisionSecondMoments.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
