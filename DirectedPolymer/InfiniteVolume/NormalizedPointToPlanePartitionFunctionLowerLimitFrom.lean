module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


noncomputable def normalizedPointToPlanePartitionFunctionLowerLimitFrom {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m : ℕ) (x : LatticeSite d) : ℝ≥0∞ :=
  normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (environmentShift m 0 ω) x

end
end DirectedPolymer
