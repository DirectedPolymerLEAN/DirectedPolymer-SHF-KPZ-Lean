module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderSupport
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem A4 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 < r) (hν₀ : ∀ᵐ r ∂ν, 0 < r)
  (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (hint : Integrable f ν),
  Integrable f μ ∧ (∫ r, f r ∂μ) ≤ ∫ r, f r ∂ν
) := by
  intro μ ν h hμ hν f hf hi
  exact compare_on_support h (S := Set.Ioi 0) zero_lt_one hμ hν hi (positive_support_line hf)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
