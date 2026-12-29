module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem A1 : (
∀ {ι : Type u} [Countable ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
  (hfm : Monotone f) (hgm : Monotone g)
  (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y),
  let P := Measure.infinitePi μ
  Integrable f P → Integrable g P → Integrable (fun y => f y * g y) P →
    (∫ y, f y ∂P) * (∫ y, g y ∂P) ≤ ∫ y, f y * g y ∂P
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.A1

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
