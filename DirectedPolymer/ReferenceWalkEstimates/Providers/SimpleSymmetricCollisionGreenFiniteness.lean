module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.SimpleSymmetricEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top : (
∀ (d : ℕ+), 3 ≤ (d : ℕ) →
  referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) < ⊤
) := by
  exact @simpleSymmetric_collisionGreen_lt_top
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
