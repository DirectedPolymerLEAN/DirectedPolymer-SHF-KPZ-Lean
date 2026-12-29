module

public import DirectedPolymer.WalkBounds.Proofs.Simple

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem simpleSymmetricStepDistribution_hasSubgaussianMGF : (
∀ (d : ℕ+) (b : Fin d.val),
  HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) 1
    (simpleSymmetricStepDistribution d).toMeasure
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.simpleSymmetricStepDistribution_hasSubgaussianMGF

end
end DirectedPolymer.Internal.WalkBounds.Providers
