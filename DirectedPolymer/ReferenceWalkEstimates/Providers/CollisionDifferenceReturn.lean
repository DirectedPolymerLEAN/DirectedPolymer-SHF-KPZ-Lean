module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentitiesConvolution

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_eq_difference_return_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    referenceWalkTransitionProbability (differenceStepDistribution p)
      0 n (Nat.zero_le n) 0 0
) := by exact collision_eq_difference_return

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
