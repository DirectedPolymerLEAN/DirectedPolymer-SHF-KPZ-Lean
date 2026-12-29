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

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (y : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf y =
    pointToPointPartitionFunction p w s u hsu x y *
      partitionFunctionWithTerminalCondition p w u N huN y v /
      partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B3

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
