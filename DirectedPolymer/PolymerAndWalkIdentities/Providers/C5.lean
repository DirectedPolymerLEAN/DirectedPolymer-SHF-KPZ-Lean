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

theorem C5 : (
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
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C5

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
