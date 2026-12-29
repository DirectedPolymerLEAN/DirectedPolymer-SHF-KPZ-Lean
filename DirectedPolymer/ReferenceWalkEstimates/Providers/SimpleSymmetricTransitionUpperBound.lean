module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.SimpleSymmetricEstimates

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkTransitionProbability_simpleSymmetric_upper : (
∀ (d : ℕ+), ∃ C : ℝ, 0 < C ∧
  ∀ (m n : ℕ) (hmn : m ≤ n), m < n →
    ∀ (x y : LatticeSite d),
      referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
        m n hmn x y ≤
          ENNReal.ofReal
            (C * Real.rpow ((n - m : ℕ) : ℝ) (-((d : ℕ) : ℝ) / 2))
) := by
  exact @simpleSymmetric_transition_upper
end
end DirectedPolymer.Internal.ReferenceWalkEstimates
