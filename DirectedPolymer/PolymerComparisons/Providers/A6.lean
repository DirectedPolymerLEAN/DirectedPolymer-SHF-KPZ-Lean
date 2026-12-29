module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA6

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem A6 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 ≤ r) (hν₀ : ∀ᵐ r ∂ν, 0 ≤ r) (r : ℝ) (hr : 0 < r) (hr₁ : r < 1),
  (∫⁻ w, (ENNReal.ofReal w) ^ r ∂ν) ≤ ∫⁻ w, (ENNReal.ofReal w) ^ r ∂μ
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.A6

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
