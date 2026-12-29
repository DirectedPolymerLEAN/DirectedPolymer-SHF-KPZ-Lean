-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.CollisionSecondMoments.Providers.SecondMomentWeakDisorderCriterion

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPointToPlane_second_moment_bound_and_weakDisorder : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x
  (∀ n : ℕ, (∫⁻ η, (W n η) ^ 2 ∂P) ≤
    (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹) ∧
  UniformIntegrable (fun n : ℕ => fun η : Ω => (W n η).toReal) 1 P ∧
  WeakDisorder p ν β hExp P ω x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CollisionSecondMoments.normalizedPointToPlane_second_moment_bound_and_weakDisorder
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
