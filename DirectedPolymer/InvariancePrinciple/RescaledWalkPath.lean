module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def rescaledWalkPath {d : ℕ+} (c : Fin (d : ℕ) → ℝ)
    (scale : ℕ → ℝ) (n : ℕ) (b : ℕ → LatticeSite d) :
    C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ) :=
  ⟨fun t i => (∑ k ∈ Finset.range n,
    min 1 (max 0 (t.val * (n : ℝ) - (k : ℝ))) * ((b k i : ℝ) - c i)) / scale n,
    by fun_prop⟩

end
end DirectedPolymer
