module

public import DirectedPolymer.WalkBounds.Proofs.Walk

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem referenceWalk_maximal_displacement_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hMean : ∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0)
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) / C ^ 2
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.referenceWalk_maximal_displacement_le

end
end DirectedPolymer.Internal.WalkBounds.Providers
