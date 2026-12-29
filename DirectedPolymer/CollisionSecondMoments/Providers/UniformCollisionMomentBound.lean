module

public import DirectedPolymer.CollisionSecondMoments.WalkBound

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem referenceWalk_collision_moment_le_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞)
  (hSmall : χ * referenceWalkCollisionGreenFunction p < 1) (n : ℕ),
  (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b *
      (1 + χ) ^ pathCollisionLocalTime n a b) ≤
    (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
) := by
  exact DirectedPolymer.Internal.CollisionSecondMoments.uniform_collision_moment_bound

end
end DirectedPolymer.Internal.CollisionSecondMoments
