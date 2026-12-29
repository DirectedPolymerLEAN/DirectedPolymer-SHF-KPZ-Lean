module

public import DirectedPolymer.Donsker.Providers.Support.ResultB3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem B3 : (
∀ d : ℕ+,
  referenceWalkCovariance (simpleSymmetricStepDistribution d)
    (simpleSymmetricStepDistribution_mean_and_second_moment d).2.1 =
    ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
) := @DirectedPolymer.Internal.Donsker.Proofs.B3

end
end DirectedPolymer.Internal.Donsker.Providers
