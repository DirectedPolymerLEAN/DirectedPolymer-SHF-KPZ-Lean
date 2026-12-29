module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB6

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem B6 : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N))
  (hAbs₁ : Integrable (fun r : ℝ => |r|) ν₁) (hAbs₂ : Integrable (fun r : ℝ => |r|) ν₂),
  normalizedFreeEnergy p₂ ν₂ β₂ hExp₂ hAbs₂ ≤ normalizedFreeEnergy p₁ ν₁ β₁ hExp₁ hAbs₁
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.B6

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
