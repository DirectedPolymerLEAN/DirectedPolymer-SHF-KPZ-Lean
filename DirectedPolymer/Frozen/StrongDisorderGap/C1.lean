-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Strong disorder and negative normalized free energy. Approved 18 December 2026, C1. -/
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

import DirectedPolymer.StrongDisorderGap.Providers.C1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem logarithmic_short_block_tail_of_strongDisorder : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ u : ℝ, U₀ ≤ u → ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
        ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
          P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
            p ν β hExp (fun j => ω j η) m (m + s.val) (Nat.le_add_right m s.val) x}
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StrongDisorderGap.Providers.C1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
