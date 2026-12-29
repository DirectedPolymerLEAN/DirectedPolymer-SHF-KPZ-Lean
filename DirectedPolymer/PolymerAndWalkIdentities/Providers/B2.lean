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

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsN : s ≤ N) (y : LatticeSite d)
    (A : Set (PathIncrements d (N - s))),
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let E := {a | pathPosition m N x a ⟨s, hms, hsN⟩ = y ∧
    pathSegmentIncrements m N s N hms hsN le_rfl a ∈ A}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hpos : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hfin : pointToPointPartitionFunction p w m s hms x y ≠ ∞),
      PMF.map (pathSegmentIncrements m N m s le_rfl hms hsN) (μ.filter E h) =
        pointToPointPolymerMeasure p w m s hms x y hpos hfin
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B2

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
