module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def l2CriticalInverseTemperature {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
    (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
    b = (β : ℝ≥0∞) ∧
    normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1}

end
end DirectedPolymer
