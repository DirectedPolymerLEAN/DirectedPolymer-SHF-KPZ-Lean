-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Recurrent collisions and fractional moments. Approved 18 December 2026, A4. -/
module

public import DirectedPolymer.WeightedCollisionSummability
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import DirectedPolymer.Frozen.Spine.PathTiltedDisorderMeasureSpec

public import DirectedPolymer.RecurrentCollisions.DisorderTiltTotalVariationDistance
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform

import DirectedPolymer.RecurrentCollisions.Providers.A4
public import DirectedPolymer.Frozen.StrongDisorderGap.B1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (a : ℝ) (_ha : 0 < a) (_hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  (l2CriticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞) ∧
  (criticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RecurrentCollisions.Providers.A4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
