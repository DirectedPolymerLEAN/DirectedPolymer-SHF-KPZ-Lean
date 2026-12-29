module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem A1 : (
∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν),
  ConvexOrder μ ν ↔
    (∫ r, r ∂μ) = (∫ r, r ∂ν) ∧
    ∀ a : ℝ, (∫ r, max (r - a) 0 ∂μ) ≤ ∫ r, max (r - a) 0 ∂ν
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.A1

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
