module

public import DirectedPolymer.CollisionSecondMoments.Variance

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem normalizedDisorderWeight_second_moment_and_variance : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  (∫⁻ r, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) ^ 2 ∂ν) =
    1 + normalizedDisorderWeightVariance ν β hExp ∧
  (normalizedDisorderWeightVariance ν β hExp ≠ ⊤ ↔
    Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) ∧
  ∀ hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν,
    normalizedDisorderWeightVariance ν β hExp =
      ENNReal.ofReal (Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) - 1)
) := by
  exact DirectedPolymer.Internal.CollisionSecondMoments.weight_second_moment_and_variance

end
end DirectedPolymer.Internal.CollisionSecondMoments
