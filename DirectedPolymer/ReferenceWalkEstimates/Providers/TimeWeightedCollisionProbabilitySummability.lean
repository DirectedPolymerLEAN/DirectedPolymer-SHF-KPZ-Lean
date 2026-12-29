module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.CollisionEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_first_moment_summable : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  5 ≤ stepDistributionSupportAffineDimension p →
  Summable (fun n : ℕ+ => (n : ℝ) *
    (referenceWalkCollisionProbability p (n : ℕ)).toReal)
) := by
  exact @collisionProbability_first_moment_summable
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
