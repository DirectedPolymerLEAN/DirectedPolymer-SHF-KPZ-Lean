module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC6

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem C6 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν) (x : LatticeSite d) (_hβ : 0 ≤ β),
  let p := simpleSymmetricStepDistribution d
  StrongDisorder p ν β hExp P ω x ↔ normalizedFreeEnergy p ν β hExp hAbs < 0
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.C6

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
