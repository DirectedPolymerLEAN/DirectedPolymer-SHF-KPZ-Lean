-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PathPosition
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt

import DirectedPolymer.WalkBounds.Providers.A4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem simpleSymmetricStepDistribution_mean_and_second_moment : (
∀ (d : ℕ+),
  let p := simpleSymmetricStepDistribution d
  (∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0) ∧
  (∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure) ∧
  (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.simpleSymmetricStepDistribution_mean_and_second_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
