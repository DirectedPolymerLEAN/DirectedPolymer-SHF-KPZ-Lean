-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.CollisionSecondMoments.Providers.PartitionFunctionSecondMoment

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x) ^ 2 ∂P) =
    ∑' a : PathIncrements d (n - m), ∑' b : PathIncrements d (n - m),
      referencePathProbability p a * referencePathProbability p b *
        (1 + normalizedDisorderWeightVariance ν β hExp) ^
          pathCollisionLocalTime (n - m) a b
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CollisionSecondMoments.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
