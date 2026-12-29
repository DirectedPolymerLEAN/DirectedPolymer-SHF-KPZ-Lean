-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4
import DirectedPolymer.MixedSecondMomentsAndOverlap.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem referenceWalkCollisionProbabilityFromSites_identities_and_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (x y : LatticeSite d) (k : ℕ),
  let q := referenceWalkCollisionProbabilityFromSites p
  q x y k = referenceWalkTransitionProbability (differenceStepDistribution p)
    0 k (Nat.zero_le k) 0 (y - x) ∧
  ((∀ z, p (-z) = p z) →
    q x y k = referenceWalkTransitionProbability p 0 (2 * k) (Nat.zero_le _) x y) ∧
  q x y k ≤ referenceWalkCollisionProbability p k ∧
  q x x k = referenceWalkCollisionProbability p k ∧
  referenceWalkCollisionGreenFunctionFromSites p x x = referenceWalkCollisionGreenFunction p ∧
  (∀ a b : PathIncrements d k, pathCollisionLocalTimeFromSites x x a b =
    pathCollisionLocalTime k a b)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers.referenceWalkCollisionProbabilityFromSites_identities_and_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
