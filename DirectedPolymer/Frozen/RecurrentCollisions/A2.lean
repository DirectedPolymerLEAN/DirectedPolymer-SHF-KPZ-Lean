-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Recurrent collisions and fractional moments. Approved 18 December 2026, A2. -/
module

public import DirectedPolymer.WeightedCollisionSummability
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import DirectedPolymer.Frozen.Spine.PathTiltedDisorderMeasureSpec

public import DirectedPolymer.RecurrentCollisions.DisorderTiltTotalVariationDistance
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform

import DirectedPolymer.RecurrentCollisions.Providers.A2
public import DirectedPolymer.Frozen.StrongDisorderGap.B1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem strongDisorder_of_collisionGreenFunction_eq_top : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (_hβ : β ≠ 0)
  (_hG : referenceWalkCollisionGreenFunction p = ∞) (x : LatticeSite d),
  StrongDisorder p ν β hExp P ω x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RecurrentCollisions.Providers.A2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
