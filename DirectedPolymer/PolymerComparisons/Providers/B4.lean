module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem B4 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (q : PMF (LatticeSite d)) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw
    (p.bind (fun x => q.map (fun y => x + y))) ν β hExp N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β hExp N)
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.B4

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
