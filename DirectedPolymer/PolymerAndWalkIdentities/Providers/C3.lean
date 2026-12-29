module

public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Collision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
public section

theorem C3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  0 < referenceWalkMeetingProbability p ∧
  referenceWalkMeetingProbability p ≤ 1 ∧
  referenceWalkMeetingProbability p = referenceWalkReturnProbability (differenceStepDistribution p)
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C3

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
