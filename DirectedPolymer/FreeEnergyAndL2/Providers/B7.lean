module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdComparison
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem criticalInverseTemperatures_pos_of_three_le_supportAffineDimension : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hd : 3 ≤ stepDistributionSupportAffineDimension p)
  (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  0 < l2CriticalInverseTemperature p ν ∧ 0 < criticalInverseTemperature p ν
) := by
  intro d p ν _ hd a ha he
  have h := threshold_pos_of_finite_green p ν
    (referenceWalkCollisionGreenFunction_lt_top p hd) a ha he
  exact ⟨h, h.trans_le (threshold_le_critical p ν)⟩

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
