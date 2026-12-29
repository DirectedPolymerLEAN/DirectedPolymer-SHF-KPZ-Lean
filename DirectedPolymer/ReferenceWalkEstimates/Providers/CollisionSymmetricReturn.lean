module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentitiesConvolution

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_eq_return_probability_of_symmetric : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  (∀ z : LatticeSite d, p (-z) = p z) →
  ∀ n : ℕ,
    referenceWalkCollisionProbability p n =
      referenceWalkTransitionProbability p
        0 (2 * n) (Nat.zero_le (2 * n)) 0 0
) := by exact collision_eq_return_of_symmetric

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
