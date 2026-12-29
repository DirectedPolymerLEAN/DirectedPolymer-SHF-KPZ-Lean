-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Strong disorder and negative normalized free energy. Approved 18 December 2026, C2. -/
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

import DirectedPolymer.StrongDisorderGap.Providers.C2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  normalizedFreeEnergy p ν β hExp hAbs < 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StrongDisorderGap.Providers.C2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
