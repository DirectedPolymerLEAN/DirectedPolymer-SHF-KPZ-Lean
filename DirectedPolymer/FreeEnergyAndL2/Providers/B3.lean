module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdBasic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hgt : l2CriticalInverseTemperature p ν < ENNReal.ofReal β),
  1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
) := by
  exact above_threshold

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
