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
import DirectedPolymer.ReferenceWalkEstimates.Providers.TransitionConcatenation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem referenceWalkTransitionProbability_concatenation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x y : LatticeSite d),
  referenceWalkTransitionProbability p m n (Nat.le_trans hmk hkn) x y =
    ∑' z : LatticeSite d,
      referenceWalkTransitionProbability p m k hmk x z *
        referenceWalkTransitionProbability p k n hkn z y
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkEstimates.referenceWalkTransitionProbability_concatenation
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
