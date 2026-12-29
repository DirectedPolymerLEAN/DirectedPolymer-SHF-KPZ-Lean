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

theorem A6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  let partialDerivative := fun (k : ↥(Finset.Icc a b)) (y : LatticeSite d) =>
    deriv (fun r : ℝ => Real.log
      (partitionFunctionWithTerminalCondition p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x v).toReal)
      (ω (time k, y))
  (∀ k, Summable (fun y => (partialDerivative k y) ^ 2)) ∧
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d, (partialDerivative k y) ^ 2) =
    β ^ 2 * ∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
      ((PMF.map (fun z => pathPosition m N x z
        ⟨k.val, hma.le.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) μ y).toReal) ^ 2
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.A6

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
