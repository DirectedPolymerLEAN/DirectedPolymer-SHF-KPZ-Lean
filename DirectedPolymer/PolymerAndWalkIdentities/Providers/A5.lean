module

public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Site

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
public section

theorem A5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C),
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  ∃ (hp' : ∀ r : ℝ, 0 < partitionFunctionWithTerminalCondition p (w r) m N hmN x v)
    (hf' : ∀ r : ℝ, partitionFunctionWithTerminalCondition p (w r) m N hmN x v ≠ ∞),
    let μ := fun r : ℝ =>
      polymerMeasureWithTerminalCondition p (w r) m N hmN x v (hp' r) (hf' r)
    let E := fun r : ℝ => ∑' a, (μ r a).toReal * F a
    ∀ r : ℝ, HasDerivAt E
      (β * ((∑' a, if hit a then (μ r a).toReal * F a else 0) -
        E r * ∑' a, if hit a then (μ r a).toReal else 0)) r
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.A5

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
