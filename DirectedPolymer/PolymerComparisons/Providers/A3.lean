module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem A3 : (
∀ {Ω : Type u} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
  (X : Ω → ℝ) (hX : Integrable X P),
  ConvexOrder (P.map (P[X | m])) (P.map X)
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.A3

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
