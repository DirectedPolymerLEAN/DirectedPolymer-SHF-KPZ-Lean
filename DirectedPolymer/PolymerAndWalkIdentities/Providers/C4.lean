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

theorem C4 : (
∀ d : ℕ+,
  referenceWalkMeetingProbability (simpleSymmetricStepDistribution d) =
    referenceWalkReturnProbability (simpleSymmetricStepDistribution d)
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C4

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
