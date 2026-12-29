module

public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Markov

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
public section

theorem B5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s : ℕ) (hms : m ≤ s) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z)
    (hf : pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z ≠ ∞)
    (y : LatticeSite d),
  backwardPolymerTransitionProbability p w m s (s+1) hms (Nat.le_succ s) x z hp hf y =
    pointToPointPartitionFunction p w m s hms x y * p (z - y) *
      ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, z)).val /
      pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B5

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
