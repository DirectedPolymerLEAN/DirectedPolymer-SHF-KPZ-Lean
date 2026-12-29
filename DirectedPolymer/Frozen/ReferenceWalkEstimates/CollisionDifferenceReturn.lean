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
import DirectedPolymer.ReferenceWalkEstimates.Providers.CollisionDifferenceReturn

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem referenceWalkCollisionProbability_eq_difference_return_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    referenceWalkTransitionProbability (differenceStepDistribution p)
      0 n (Nat.zero_le n) 0 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkEstimates.referenceWalkCollisionProbability_eq_difference_return_probability
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
