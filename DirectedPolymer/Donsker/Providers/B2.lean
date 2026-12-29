module

public import DirectedPolymer.Donsker.Providers.Support.ResultB2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
  (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  TendstoInDistribution (rescaledWalkPath c (fun j => Real.sqrt j))
    atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
) := @DirectedPolymer.Internal.Donsker.Proofs.B2

end
end DirectedPolymer.Internal.Donsker.Providers
