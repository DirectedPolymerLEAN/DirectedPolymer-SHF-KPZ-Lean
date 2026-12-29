module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 ≤ β) (hlt : ENNReal.ofReal β < l2CriticalInverseTemperature p ν),
  ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
    normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1
) := by
  exact below_threshold

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
