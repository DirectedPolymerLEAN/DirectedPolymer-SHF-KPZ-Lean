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

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsN : s ≤ N) (y : LatticeSite d)
    (A : Set (PathIncrements d (s - m))),
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let E := {a | pathPosition m N x a ⟨s, hms, hsN⟩ = y ∧
    pathSegmentIncrements m N m s le_rfl hms hsN a ∈ A}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hpos : 0 < partitionFunctionWithTerminalCondition p w s N hsN y v)
      (hfin : partitionFunctionWithTerminalCondition p w s N hsN y v ≠ ∞),
      PMF.map (pathSegmentIncrements m N s N hms hsN le_rfl) (μ.filter E h) =
        polymerMeasureWithTerminalCondition p w s N hsN y v hpos hfin
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.B1

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
