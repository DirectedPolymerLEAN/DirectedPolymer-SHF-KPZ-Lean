-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.HigherMoments.Providers.SimpleSymmetricWeakDisorder

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem simpleSymmetric_weakDisorder_of_variance_mul_green_le_one : (
∀ {d : ℕ+} (_hd3 : 3 ≤ (d : ℕ))
  {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
    WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.HigherMoments.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
