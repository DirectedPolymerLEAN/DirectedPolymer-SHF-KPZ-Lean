module

public import DirectedPolymer.WalkBounds.Proofs.Simple

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem simpleSymmetricStepDistribution_mean_and_second_moment : (
∀ (d : ℕ+),
  let p := simpleSymmetricStepDistribution d
  (∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0) ∧
  (∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure) ∧
  (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) = 1
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.simpleSymmetricStepDistribution_mean_and_second_moment

end
end DirectedPolymer.Internal.WalkBounds.Providers
