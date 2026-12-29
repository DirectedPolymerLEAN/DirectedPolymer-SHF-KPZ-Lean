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

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  referenceWalkReturnProbability p ≤ 1 ∧
  ∀ n : ℕ, referenceWalkTransitionProbability p 0 (n+1) (Nat.zero_le _) 0 0 =
    ∑ j ∈ Finset.range (n+1), referenceWalkFirstReturnProbability p (j+1) *
      referenceWalkTransitionProbability p 0 (n-j) (Nat.zero_le _) 0 0
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C1

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
