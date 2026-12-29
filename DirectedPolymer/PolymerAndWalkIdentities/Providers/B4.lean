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

theorem B4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s N : ℕ) (hs : s + 1 ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v ≠ ∞)
    (y : LatticeSite d),
  forwardPolymerTransitionProbability p w s (s+1) N (Nat.le_succ s) hs x v hp hf y =
    p (y - x) * ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, y)).val *
      partitionFunctionWithTerminalCondition p w (s+1) N hs y v /
      partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B4

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
