module

public import DirectedPolymer.WalkBounds.Proofs.Cells

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem referenceWalk_probability_coarseLatticeCell_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
  (u y x : LatticeSite d) (hx : x ∈ coarseLatticeCell l u),
  let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
  μ.real {a | pathPosition 0 n.val x a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
      coarseLatticeCell l (u + y)} ≤
    2 * (d.val : ℝ) *
      Real.exp (-((max (‖y‖ - 1) 0) ^ 2) / (2 * (c : ℝ)))
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.referenceWalk_probability_coarseLatticeCell_le

end
end DirectedPolymer.Internal.WalkBounds.Providers
