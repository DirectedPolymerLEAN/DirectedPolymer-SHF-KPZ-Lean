module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.GaussianUpper

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Providers
public section

theorem referenceWalkTransitionProbability_gaussian_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ≥0) (hc : 0 < c)
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (m n : ℕ) (hmn : m < n) (x y : LatticeSite d),
      let t : ℝ := ((n - m : ℕ) : ℝ)
      let s := stepDistributionSupportAffineDimension p
      referenceWalkTransitionProbability p m n hmn.le x y ≤
        ENNReal.ofReal (C * Real.rpow t (-(s : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (4 * (c : ℝ) * t)))
) := by
  exact DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs.referenceWalkTransitionProbability_gaussian_upper

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Providers
