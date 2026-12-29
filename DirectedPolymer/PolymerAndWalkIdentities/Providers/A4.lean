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

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  HasDerivAt (fun r => Real.log
    (partitionFunctionWithTerminalCondition p (w r) m N hmN x v).toReal)
    (β * q) (ω (k, y))
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.A4

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
