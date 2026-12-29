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

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d) (r : ℝ) (hr : 0 < r)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C),
  let w' := Function.update w (k, y)
    (⟨r * (w (k, y)).val, mul_pos hr (w (k, y)).property⟩ : {z : ℝ // 0 < z})
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  ∃ (hp' : 0 < partitionFunctionWithTerminalCondition p w' m N hmN x v)
    (hf' : partitionFunctionWithTerminalCondition p w' m N hmN x v ≠ ∞),
    let μ' := polymerMeasureWithTerminalCondition p w' m N hmN x v hp' hf'
    (∑' a, (μ' a).toReal * F a) =
      ((∑' a, (μ a).toReal * F a) +
        (r - 1) * ∑' a, if hit a then (μ a).toReal * F a else 0) /
          (1 - q + r * q)
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.A2

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
