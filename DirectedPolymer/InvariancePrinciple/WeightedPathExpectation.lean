module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def weightedPathExpectation {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) : ℝ :=
  ∫ b, F b * ∏ j : Fin N, w (⟨j.val + 1, Nat.succ_pos _⟩,
    x + ∑ i ∈ Finset.range (j.val + 1), b i) ∂referenceWalkIncrementLaw p

end
end DirectedPolymer
