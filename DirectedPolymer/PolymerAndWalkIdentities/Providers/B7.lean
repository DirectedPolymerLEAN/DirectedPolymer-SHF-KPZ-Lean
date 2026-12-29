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

theorem B7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m u (hms.trans hsu) x z)
    (hf : pointToPointPartitionFunction p w m u (hms.trans hsu) x z ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (a : LatticeSite d),
  backwardPolymerTransitionProbability p w m s u hms hsu x z hp hf a =
    ∑' y : LatticeSite d,
      if h : 0 < pointToPointPartitionFunction p w m t (hms.trans hst) x y ∧
             pointToPointPartitionFunction p w m t (hms.trans hst) x y ≠ ∞ then
        backwardPolymerTransitionProbability p w m t u (hms.trans hst) htu x z hp hf y *
        backwardPolymerTransitionProbability p w m s t hms hst x y h.1 h.2 a
      else 0
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B7

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
