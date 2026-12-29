module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkTransitionProbability_concatenation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x y : LatticeSite d),
  referenceWalkTransitionProbability p m n (Nat.le_trans hmk hkn) x y =
    ∑' z : LatticeSite d,
      referenceWalkTransitionProbability p m k hmk x z *
        referenceWalkTransitionProbability p k n hkn z y
) := by exact transition_concatenation

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
