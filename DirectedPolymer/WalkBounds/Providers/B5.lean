module

public import DirectedPolymer.WalkBounds.Proofs.Cells

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem referenceWalk_coarseLatticeCell_fractional_moment_tail : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c)
  (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε),
  ∃ R : ℕ, 0 < R ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2) (u : LatticeSite d),
      let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
      (∑' y : {y : LatticeSite d // (R : ℝ) ≤ ‖y‖},
        (⨆ x : ↥(coarseLatticeCell l u),
          μ {a | pathPosition 0 n.val x.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
            coarseLatticeCell l (u + y.val)}) ^ θ) ≤ ENNReal.ofReal ε
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.referenceWalk_coarseLatticeCell_fractional_moment_tail

end
end DirectedPolymer.Internal.WalkBounds.Providers
