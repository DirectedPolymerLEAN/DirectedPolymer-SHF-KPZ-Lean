module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem B2 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) (N : ℕ),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β₂ hExp₂ N)
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.B2

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
