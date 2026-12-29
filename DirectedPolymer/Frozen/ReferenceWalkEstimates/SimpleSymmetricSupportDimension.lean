-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
import DirectedPolymer.ReferenceWalkEstimates.Providers.SimpleSymmetricSupportDimension

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem stepDistributionSupportAffineDimension_simpleSymmetric : (
∀ (d : ℕ+),
  stepDistributionSupportAffineDimension
    (simpleSymmetricStepDistribution d) = (d : ℕ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkEstimates.stepDistributionSupportAffineDimension_simpleSymmetric
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
