module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem A2 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (L₁ L₂ : ℕ) (a b : ℝ≥0∞),
  let R := fun (L : ℕ) (a : ℝ≥0∞) =>
    P {η | a < normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
  R L₁ a * R L₂ b ≤ R (L₁ + L₂) (a * b)
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.A2

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
