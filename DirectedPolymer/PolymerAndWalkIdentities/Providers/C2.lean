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

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkFirstReturnProbability (differenceStepDistribution p) n =
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if 0 < n ∧
        pathPosition 0 n 0 a ⟨n, Nat.zero_le _, le_rfl⟩ =
          pathPosition 0 n 0 b ⟨n, Nat.zero_le _, le_rfl⟩ ∧
        pathCollisionLocalTime n a b = 1
      then referencePathProbability p a * referencePathProbability p b else 0
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C2

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
