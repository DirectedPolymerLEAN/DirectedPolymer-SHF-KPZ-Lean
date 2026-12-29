module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartExceedance
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB6
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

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
) := by
  exact @restart_exceedance_of_divergence @B6.{0}

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
