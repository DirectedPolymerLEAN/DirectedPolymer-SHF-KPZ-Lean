module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem A5 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 ≤ r) (hν₀ : ∀ᵐ r ∂ν, 0 ≤ r) (r : ℝ) (hr : 1 ≤ r),
  (∫⁻ w, (ENNReal.ofReal w) ^ r ∂μ) ≤ ∫⁻ w, (ENNReal.ofReal w) ^ r ∂ν
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.A5

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
