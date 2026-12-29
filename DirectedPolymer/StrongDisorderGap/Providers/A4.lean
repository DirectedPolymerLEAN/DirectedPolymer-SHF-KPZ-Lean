module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem A4 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (_hTail : ∀ ρ : ℝ, 0 < ρ → ∀ U : ℝ, ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
    ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
      P {η | ENNReal.ofReal u < ⨆ L : ℕ,
        normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}),
  HasLogarithmicShortBlockTail p ν β hExp P ω
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.A4

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
