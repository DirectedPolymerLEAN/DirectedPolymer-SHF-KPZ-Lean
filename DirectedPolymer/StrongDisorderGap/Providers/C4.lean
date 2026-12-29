module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem C4 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hβ : 0 ≤ β) (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure),
  normalizedFreeEnergy p ν β hExp hAbs < 0 ↔ criticalInverseTemperature p ν < ENNReal.ofReal β
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.C4

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
