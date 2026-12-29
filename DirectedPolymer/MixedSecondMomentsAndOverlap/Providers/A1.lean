module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A1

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

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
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
  @DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs.referenceWalkCollisionProbabilityFromSites_identities_and_bound

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
