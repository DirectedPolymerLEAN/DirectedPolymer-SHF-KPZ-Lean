-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PathPosition
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.SubGaussian

import DirectedPolymer.WalkBounds.Providers.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem simpleSymmetricStepDistribution_hasSubgaussianMGF : (
∀ (d : ℕ+) (b : Fin d.val),
  HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) 1
    (simpleSymmetricStepDistribution d).toMeasure
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.simpleSymmetricStepDistribution_hasSubgaussianMGF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
