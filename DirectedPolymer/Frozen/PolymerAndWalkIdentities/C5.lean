-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.LocalizationAndBridges
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
import DirectedPolymer.PolymerAndWalkIdentities.Providers.C5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem tendsto_referenceWalk_collision_probabilities : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (k : ℕ),
  Tendsto (fun n : ℕ =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if k ≤ pathCollisionLocalTime n a b
      then referencePathProbability p a * referencePathProbability p b else 0)
    atTop (𝓝 (referenceWalkMeetingProbability p ^ k)) ∧
  Tendsto (fun n : ℕ =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if pathCollisionLocalTime n a b = k
      then referencePathProbability p a * referencePathProbability p b else 0)
    atTop (𝓝 (referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.C5
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
