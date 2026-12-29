module

public import DirectedPolymer.Donsker.Providers.Support.ResultB4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem B4 : (
∀ d : ℕ+,
  let p := simpleSymmetricStepDistribution d
  let covMatrix := ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  ∃ μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ),
    IsBrownianMotionLaw covMatrix μ ∧
    (∀ ρ, IsBrownianMotionLaw covMatrix ρ → ρ = μ) ∧
    TendstoInDistribution (rescaledWalkPath 0 (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
) := @DirectedPolymer.Internal.Donsker.Proofs.B4

end
end DirectedPolymer.Internal.Donsker.Providers
