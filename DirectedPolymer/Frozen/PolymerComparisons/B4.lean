-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Convex order, partition functions and weak disorder. Approved 18 December 2026, B4. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

import DirectedPolymer.PolymerComparisons.Providers.B4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem convexOrder_of_convolution : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (q : PMF (LatticeSite d)) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw
    (p.bind (fun x => q.map (fun y => x + y))) ν β hExp N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β hExp N)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerComparisons.Providers.B4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
