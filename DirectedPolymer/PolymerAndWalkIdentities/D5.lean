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

noncomputable def referenceWalkFirstReturnProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n,
    if 0 < n ∧ pathPosition 0 n 0 a ⟨n, Nat.zero_le _, le_rfl⟩ = 0 ∧
        ∀ j : Set.Icc 0 n, 0 < j.val → j.val < n → pathPosition 0 n 0 a j ≠ 0
    then referencePathProbability p a else 0

end
end DirectedPolymer
