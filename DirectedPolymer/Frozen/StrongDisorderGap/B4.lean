-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Strong disorder and negative normalized free energy. Approved 18 December 2026, B4. -/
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

import DirectedPolymer.StrongDisorderGap.Providers.B4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem expected_normalizedPartitionFunctionSuprema_comparison_uniform : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n₀ : ℕ+) (g : ℝ≥0)
  (_hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ+) (p : PMF (LatticeSite d))
      (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StrongDisorderGap.Providers.B4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
