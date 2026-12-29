module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ConvexOrder (ν₁.map (fun r => (normalizedDisorderWeight ν₁ β₁ hExp₁ r).val))
    (ν₂.map (fun r => (normalizedDisorderWeight ν₂ β₂ hExp₂ r).val))) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν₂ β₂ hExp₂ N)
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.B3

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
