module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionGreenFunction_pos : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  0 < referenceWalkCollisionGreenFunction p
) := by exact collisionGreen_pos

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
