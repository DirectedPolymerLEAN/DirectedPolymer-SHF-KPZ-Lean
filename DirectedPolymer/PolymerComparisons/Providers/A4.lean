module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem A4 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 < r) (hν₀ : ∀ᵐ r ∂ν, 0 < r)
  (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (hint : Integrable f ν),
  Integrable f μ ∧ (∫ r, f r ∂μ) ≤ ∫ r, f r ∂ν
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.A4

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
