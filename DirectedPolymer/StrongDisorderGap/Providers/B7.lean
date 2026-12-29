module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB7

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem B7 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∀ U : ℝ, ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
      ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
        P {η | ENNReal.ofReal u < ⨆ L : ℕ,
          normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.B7

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
