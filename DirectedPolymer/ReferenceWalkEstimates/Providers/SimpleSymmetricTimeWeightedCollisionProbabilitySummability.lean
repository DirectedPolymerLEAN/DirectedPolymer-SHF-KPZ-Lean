module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.SimpleSymmetricEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable : (
∀ (d : ℕ+), 5 ≤ (d : ℕ) →
  Summable (fun n : ℕ+ => (n : ℝ) *
    (referenceWalkCollisionProbability (simpleSymmetricStepDistribution d)
      (n : ℕ)).toReal)
) := by
  exact @simpleSymmetric_collision_first_moment_summable
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
