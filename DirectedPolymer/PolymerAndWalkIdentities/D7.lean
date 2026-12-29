module
public import DirectedPolymer.LocalizationAndBridges
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkMeetingProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    if 0 < pathCollisionLocalTime n a b
    then referencePathProbability p a * referencePathProbability p b else 0

end
end DirectedPolymer
