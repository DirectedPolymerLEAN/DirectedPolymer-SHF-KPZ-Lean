module

public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
@[expose] public section

/-- Variance of the positive mean-one normalized disorder weight, allowing infinity. -/
noncomputable def normalizedDisorderWeightVariance
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (((normalizedDisorderWeight ν β hExp r).val - 1) ^ 2) ∂ν

end
end DirectedPolymer
