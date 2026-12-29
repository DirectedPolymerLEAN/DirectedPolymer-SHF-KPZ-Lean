module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.SimpleSymmetricEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability : (
∀ (d : ℕ+) (n : ℕ),
  referenceWalkCollisionProbability (simpleSymmetricStepDistribution d) n =
    referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
      0 (2 * n) (Nat.zero_le (2 * n)) 0 0
) := by
  exact @simpleSymmetric_collision_return
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
