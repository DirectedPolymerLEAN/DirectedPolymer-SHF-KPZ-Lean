module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem A1 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m L : ℕ) (x : LatticeSite d),
  let M := fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  let Mpt := fun η => normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  AEMeasurable M P ∧ AEMeasurable Mpt P ∧
  1 ≤ (∫⁻ η, Mpt η ∂P) ∧ (∫⁻ η, Mpt η ∂P) ≤ (∫⁻ η, M η ∂P) ∧
  (∫⁻ η, M η ∂P) ≤ (L : ℝ≥0∞) + 1
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.A1

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
