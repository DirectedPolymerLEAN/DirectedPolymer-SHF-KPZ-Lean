module

public import DirectedPolymer.DisorderMoments.Providers.Support.ResultM13_1
public import DirectedPolymer.CollisionSecondMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer.Internal.DisorderMoments.Providers
public section
theorem M13_1 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (h : ℝ),
  let W := fun r => (normalizedDisorderWeight ν β hExp r).val
  let M := ∫⁻ r, (ENNReal.ofReal (W r)) ^ h ∂ν
  (M < ⊤ ↔ Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν) ∧
  (Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν →
    M = ENNReal.ofReal (Real.exp (cgf id ν (h * β) - h * cgf id ν β))) ∧
  (0 < h → (MemLp (fun r => W r - 1) (ENNReal.ofReal h) ν ↔ M < ⊤))
) := @DirectedPolymer.Internal.DisorderMoments.Proofs.M13_1

end
end DirectedPolymer.Internal.DisorderMoments.Providers
