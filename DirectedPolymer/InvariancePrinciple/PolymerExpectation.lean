module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def polymerExpectation {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) : ℝ :=
  weightedPathExpectation p w x N F /
    weightedPathExpectation p w x N (fun _ => 1)

end
end DirectedPolymer
