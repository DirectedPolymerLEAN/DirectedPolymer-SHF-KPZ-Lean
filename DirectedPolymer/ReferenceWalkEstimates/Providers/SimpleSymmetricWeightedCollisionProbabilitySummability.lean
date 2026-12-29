module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.SimpleSymmetricEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkCollisionProbability_simpleSymmetric_rpow_summable : (
∀ (d : ℕ+) (q : ℝ), q < ((d : ℕ) : ℝ) / 2 - 1 →
  Summable (fun n : ℕ+ =>
    Real.rpow ((n : ℕ) : ℝ) q *
      (referenceWalkCollisionProbability (simpleSymmetricStepDistribution d)
        (n : ℕ)).toReal)
) := by
  exact @simpleSymmetric_collision_rpow_summable
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
