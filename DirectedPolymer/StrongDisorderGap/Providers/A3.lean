module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (L : ℕ) (a : ℝ≥0∞) (k : ℕ+),
  let R := fun (L : ℕ) (a : ℝ≥0∞) =>
    P {η | a < normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
  (R L a) ^ k.val ≤ R (k.val * L) (a ^ k.val)
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.A3

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
