module

public import DirectedPolymer.CollisionSecondMoments.WalkIdentity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    ∑' z : LatticeSite d,
      (referenceWalkTransitionProbability p 0 n (Nat.zero_le n) 0 z) ^ 2
) := by
  exact DirectedPolymer.Internal.CollisionSecondMoments.collision_probability_identity

end
end DirectedPolymer.Internal.CollisionSecondMoments
