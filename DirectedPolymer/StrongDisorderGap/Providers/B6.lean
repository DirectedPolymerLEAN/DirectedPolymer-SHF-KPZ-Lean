module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB6

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem B6 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  (∫⁻ η, (⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x) ∂P) = ∞
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.B6

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
