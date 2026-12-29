module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
@[expose] public section

def HasLogarithmicShortBlockTail {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ u : ℝ, U₀ ≤ u → ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
      ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
        P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
          p ν β hExp (fun j => ω j η) 0 s.val (Nat.zero_le _) 0}

end
end DirectedPolymer
