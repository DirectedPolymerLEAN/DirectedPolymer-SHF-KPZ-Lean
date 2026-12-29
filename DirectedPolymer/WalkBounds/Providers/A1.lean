module

public import DirectedPolymer.WalkBounds.Proofs.Maximal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.WalkBounds.Providers
public section

theorem kolmogorov_maximal_inequality : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
  (hIndep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
  (hMean : ∀ i, (∫ η, X i η ∂P) = 0) (r : ℝ) (hr : 0 < r),
  P.real {η | ∃ k : ℕ, k ≤ n ∧
    r ≤ ‖∑ i : Fin n, if i.val < k then X i η else 0‖} ≤
    (∑ i : Fin n, ∫ η, ‖X i η‖ ^ 2 ∂P) / r ^ 2
) := by
  exact @DirectedPolymer.Internal.WalkBounds.Proofs.kolmogorov_maximal_inequality

end
end DirectedPolymer.Internal.WalkBounds.Providers
