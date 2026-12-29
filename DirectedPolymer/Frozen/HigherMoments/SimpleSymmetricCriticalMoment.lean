-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.HigherMoments.Providers.SimpleSymmetricCriticalMoment

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one : (
∀ (d : ℕ+) (_hd3 : 3 ≤ (d : ℕ)),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
      normalizedDisorderWeightVariance ν β hExp *
        referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
        Integrable (fun z => Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ)) P ∧
        (∫ z, Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ) ∂P) ≤ C
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.HigherMoments.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
