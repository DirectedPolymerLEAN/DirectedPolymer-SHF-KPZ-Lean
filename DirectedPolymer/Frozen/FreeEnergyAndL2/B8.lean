-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Free energy and the second-moment threshold. Approved 17 December 2026, B8. -/
module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

import DirectedPolymer.FreeEnergyAndL2.Providers.B8

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem l2CriticalInverseTemperature_endpoint : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 ≤ β) (hc : ENNReal.ofReal β = l2CriticalInverseTemperature p ν),
  Integrable (fun r : ℝ => Real.exp (2 * β * r)) ν ∧
  ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
    let ρ := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
    ρ ≤ 1 ∧
    (0 < β → (∃ a : ℝ, 2 * β < a ∧ Integrable (fun r : ℝ => Real.exp (a * r)) ν) →
      ρ = 1)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyAndL2.Providers.l2CriticalInverseTemperature_endpoint
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
