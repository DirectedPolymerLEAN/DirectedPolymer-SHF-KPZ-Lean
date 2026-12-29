-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Recurrent collisions and fractional moments. Approved 18 December 2026, C1. -/
module

public import DirectedPolymer.WeightedCollisionSummability
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import DirectedPolymer.Frozen.Spine.PathTiltedDisorderMeasureSpec

public import DirectedPolymer.RecurrentCollisions.DisorderTiltTotalVariationDistance
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform

import DirectedPolymer.RecurrentCollisions.Providers.C1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (_hL2 : ∀ i : Fin d.val,
    MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  referenceWalkCollisionGreenFunction p = ∞ ↔ stepDistributionSupportAffineDimension p ≤ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RecurrentCollisions.Providers.C1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
