-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Strong disorder and negative normalized free energy. Approved 18 December 2026, B1. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.NegativeFreeEnergyStrongDisorder
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPlaneFirstMoment

public import DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction

import DirectedPolymer.StrongDisorderGap.Providers.B1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem truncatedCollisionGreenFunction_identities : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n₀ : ℕ) (x y : LatticeSite d),
  let G := truncatedCollisionGreenFunction p
  G n₀ x y = G n₀ y x ∧ (∑' z : LatticeSite d, G n₀ x z) = (n₀ : ℝ≥0∞) ∧
  G n₀ x x = G n₀ 0 0 ∧
  (⨆ k : ℕ, G k x y) = referenceWalkCollisionGreenFunctionFromSites p x y ∧
  (⨆ k : ℕ, G k x x) = referenceWalkCollisionGreenFunction p
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StrongDisorderGap.Providers.B1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
