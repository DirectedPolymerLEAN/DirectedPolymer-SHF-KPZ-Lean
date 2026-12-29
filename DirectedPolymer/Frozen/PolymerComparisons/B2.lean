-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Convex order, partition functions and weak disorder. Approved 18 December 2026, B2. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

import DirectedPolymer.PolymerComparisons.Providers.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem convexOrder_of_inverseTemperature_le : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) (N : ℕ),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β₂ hExp₂ N)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerComparisons.Providers.B2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
