module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartTail
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB7
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C1 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ u : ℝ, U₀ ≤ u → ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
        ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
          P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
            p ν β hExp (fun j => ω j η) m (m + s.val) (Nat.le_add_right m s.val) x}
) := by
  exact @restart_tail_of_exceedance @B7.{0}

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
