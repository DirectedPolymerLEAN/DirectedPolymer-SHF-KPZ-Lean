module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem stepDistributionSupportAffineDimension_simpleSymmetric : (
∀ (d : ℕ+),
  stepDistributionSupportAffineDimension
    (simpleSymmetricStepDistribution d) = (d : ℕ)
) := by exact simpleSymmetric_support_affine_dimension

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
