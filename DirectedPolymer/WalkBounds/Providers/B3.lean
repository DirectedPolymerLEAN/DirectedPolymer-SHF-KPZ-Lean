module

public import DirectedPolymer.WalkBounds.Proofs.Displacement

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem referenceWalk_displacement_simpleSymmetric_le_exp : (
∀ (d : ℕ+)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => (simpleSymmetricStepDistribution d).toMeasure)
  μ.real {a | r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * ((j.val - i.val : ℕ) : ℝ)))
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.referenceWalk_displacement_simpleSymmetric_le_exp

end
end DirectedPolymer.Internal.WalkBounds.Providers
