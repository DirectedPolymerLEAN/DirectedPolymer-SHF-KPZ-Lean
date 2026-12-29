module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderCallOption
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

open DirectedPolymer.Internal.PolymerComparisons.Order
theorem A1 : (
∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν),
  ConvexOrder μ ν ↔
    (∫ r, r ∂μ) = (∫ r, r ∂ν) ∧
    ∀ a : ℝ, (∫ r, max (r - a) 0 ∂μ) ≤ ∫ r, max (r - a) 0 ∂ν
) := by
  intro μ ν hP hQ hμ hν
  have he : DirectedPolymer.ConvexOrder μ ν ↔ IsConvexOrderLe μ ν := by
    constructor
    · intro h
      exact ⟨hμ, hν, fun {f} => h.2.2.2.2 f⟩
    · intro h
      exact ⟨hP, hQ, hμ, hν, fun f hf => h.2.2 hf⟩
  rw [he, isConvexOrderLe_iff_isCallConvexOrder, isCallConvexOrder_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hμ,hν,h⟩⟩

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
