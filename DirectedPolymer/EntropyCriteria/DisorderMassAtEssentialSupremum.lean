module

public import DirectedPolymer.SizeBiasedDisorder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import DirectedPolymer.EntropyCriteria.ReferenceWalkIncrementEntropy
public import DirectedPolymer.Frozen.CriticalInverseTemperature.A2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def disorderMassAtEssentialSupremum (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : ℝ≥0∞ :=
  ν {r : ℝ | ∀ᵐ y ∂ν, y ≤ r}

end
end DirectedPolymer
