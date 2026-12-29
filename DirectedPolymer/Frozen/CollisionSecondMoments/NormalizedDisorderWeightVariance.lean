-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.CollisionSecondMoments.Providers.NormalizedDisorderWeightVariance

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedDisorderWeight_second_moment_and_variance : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  (∫⁻ r, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) ^ 2 ∂ν) =
    1 + normalizedDisorderWeightVariance ν β hExp ∧
  (normalizedDisorderWeightVariance ν β hExp ≠ ⊤ ↔
    Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) ∧
  ∀ hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν,
    normalizedDisorderWeightVariance ν β hExp =
      ENNReal.ofReal (Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) - 1)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CollisionSecondMoments.normalizedDisorderWeight_second_moment_and_variance
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
