module

public import DirectedPolymer.DisorderMoments.Providers.Support.ResultM13_3
public import DirectedPolymer.CollisionSecondMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer.Internal.DisorderMoments.Providers
public section
theorem M13_3 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (h : ℝ) (hh : 1 ≤ h) (ht : Integrable (fun r : ℝ => (max (-r) 0) ^ h) ν)
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let ξ := fun i r => (normalizedDisorderWeight ν (β i) (hExp i) r).val - 1
  let μ := ∫ r, r ∂ν
  (∀ᶠ i in l, MemLp (ξ i) (ENNReal.ofReal h) ν) ∧
  Tendsto (fun i => cgf id ν (β i) / β i) l (𝓝 μ) ∧
  (∀ᵐ r ∂ν, Tendsto (fun i => ξ i r / β i) l (𝓝 (r - μ))) ∧
  Tendsto (fun i => eLpNorm (fun r => ξ i r / β i - (r - μ))
    (ENNReal.ofReal h) ν) l (𝓝 0)
) := @DirectedPolymer.Internal.DisorderMoments.Proofs.M13_3

end
end DirectedPolymer.Internal.DisorderMoments.Providers
