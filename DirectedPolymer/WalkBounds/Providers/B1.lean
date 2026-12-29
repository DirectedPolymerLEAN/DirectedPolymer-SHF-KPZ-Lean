module

public import DirectedPolymer.WalkBounds.Proofs.Displacement

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem referenceWalk_displacement_le_of_subgaussian : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (c : ℝ) * ((j.val - i.val : ℕ) : ℝ)))
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.referenceWalk_displacement_le_of_subgaussian

end
end DirectedPolymer.Internal.WalkBounds.Providers
