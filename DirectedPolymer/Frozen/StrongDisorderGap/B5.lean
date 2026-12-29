-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Strong disorder and negative normalized free energy. Approved 18 December 2026, B5. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.NegativeFreeEnergyStrongDisorder
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
public import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricStrongDisorderCondition
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPlaneFirstMoment

public import DirectedPolymer.StrongDisorderGap.NormalizedPointToPlanePartitionFunctionSupremum
public import DirectedPolymer.StrongDisorderGap.NormalizedPointToPointPartitionFunctionSupremum
public import DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction

import DirectedPolymer.StrongDisorderGap.Providers.B5

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem expected_normalizedPartitionFunctionSuprema_comparison : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StrongDisorderGap.Providers.B5
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
