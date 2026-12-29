module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC7

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem C7 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hAbs : Integrable (fun r : ℝ => |r|) ν) (x : LatticeSite d) (_hβ : 0 ≤ β)
  (_hc : ENNReal.ofReal β = criticalInverseTemperature (simpleSymmetricStepDistribution d) ν),
  WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.C7

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
