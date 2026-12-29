module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.CollisionEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_rpow_summable : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (r : ℕ) (q : ℝ),
  r ≤ stepDistributionSupportAffineDimension p →
  q < (r : ℝ) / 2 - 1 →
  Summable (fun n : ℕ+ =>
    Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal)
) := by
  exact @collisionProbability_rpow_summable
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
