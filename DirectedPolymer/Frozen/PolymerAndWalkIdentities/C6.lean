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
import DirectedPolymer.PolymerAndWalkIdentities.Providers.C6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem referenceWalk_total_collisions_geometric : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  let P : Measure (ℕ → LatticeSite d) := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let L := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    ⨆ n : ℕ, (pathCollisionLocalTime n (fun i => z.1 i.val) (fun i => z.2 i.val) : ℝ≥0∞)
  Measurable L ∧
  (∀ k : ℕ, P.prod P {z | (k : ℝ≥0∞) ≤ L z} = referenceWalkMeetingProbability p ^ k ∧
    P.prod P {z | L z = (k : ℝ≥0∞)} =
      referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)) ∧
  P.prod P {z | L z = ∞} = if referenceWalkMeetingProbability p = 1 then 1 else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.C6
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
