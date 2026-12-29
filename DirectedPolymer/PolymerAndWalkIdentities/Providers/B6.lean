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

theorem B6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (z : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf z =
    ∑' y : LatticeSite d,
      if h : 0 < partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ∧
             partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ≠ ∞ then
        forwardPolymerTransitionProbability p w s t N hst (htu.trans huN) x v hp hf y *
        forwardPolymerTransitionProbability p w t u N htu huN y v h.1 h.2 z
      else 0
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B6

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
