module

public import DirectedPolymer.DisorderMoments.Providers.Support.ResultM13_2
public import DirectedPolymer.CollisionSecondMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer.Internal.DisorderMoments.Providers
public section
theorem M13_2 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type uι} (s : Finset ι) (β : ι → ℝ)
  (hs : ∀ A ∈ s.powerset, Integrable (fun r : ℝ => Real.exp ((∑ i ∈ A, β i) * r)) ν),
  let X := fun r : ℝ => ∏ i ∈ s, (Real.exp (β i * r - cgf id ν (β i)) - 1)
  Integrable X ν ∧ (∫ r, X r ∂ν) =
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ (s.card - A.card) *
      Real.exp (cgf id ν (∑ i ∈ A, β i) - ∑ i ∈ A, cgf id ν (β i))
) := @DirectedPolymer.Internal.DisorderMoments.Proofs.M13_2

end
end DirectedPolymer.Internal.DisorderMoments.Providers
