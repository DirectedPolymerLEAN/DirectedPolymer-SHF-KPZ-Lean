module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelUpper

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem referenceWalkTransitionProbability_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (r : ℕ),
  r ≤ stepDistributionSupportAffineDimension p →
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ) (hmn : m ≤ n), m < n →
      ∀ (x y : LatticeSite d),
        referenceWalkTransitionProbability p m n hmn x y ≤
          ENNReal.ofReal
            (C * Real.rpow ((n - m : ℕ) : ℝ) (-(r : ℝ) / 2))
) := by
  exact @transitionProbability_upper

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
