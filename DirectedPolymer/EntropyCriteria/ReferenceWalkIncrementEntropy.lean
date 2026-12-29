module

public import DirectedPolymer.SizeBiasedDisorder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import DirectedPolymer.Frozen.CriticalInverseTemperature.A2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkIncrementEntropy {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℝ≥0∞ :=
  ∑' z : LatticeSite d, ENNReal.ofReal (Real.negMulLog (p z).toReal)

end
end DirectedPolymer
