-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.CollisionSecondMoments

import DirectedPolymer.SharpSecondMoments.Providers.Walk

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

universe u

theorem referenceWalk_collision_moment_monotone_and_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b *
        (1 + χ) ^ pathCollisionLocalTime n a b
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SharpSecondMoments.Providers.referenceWalk_collision_moment_monotone_and_iSup
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
