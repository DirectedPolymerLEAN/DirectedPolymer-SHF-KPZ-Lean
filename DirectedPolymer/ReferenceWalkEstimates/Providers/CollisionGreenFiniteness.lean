module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.CollisionEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionGreenFunction_lt_top : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  3 ≤ stepDistributionSupportAffineDimension p →
  referenceWalkCollisionGreenFunction p < ⊤
) := by
  exact @collisionGreen_lt_top
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
