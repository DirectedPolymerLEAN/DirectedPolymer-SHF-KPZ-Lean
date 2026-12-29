module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC5

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem C5 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (x : LatticeSite d) (_hβ : 0 ≤ β)
  (_hc : ENNReal.ofReal β = criticalInverseTemperature p ν)
  (_hGap : l2CriticalInverseTemperature p ν < criticalInverseTemperature p ν),
  WeakDisorder p ν β hExp P ω x
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.C5

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
