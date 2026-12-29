module

public import DirectedPolymer.ShortBlockTails.Proofs.Event

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
  let A := {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) m n hmn x}
  u * P.real A ≤ (sizeBiasedDisorderMeasure p ν β hExp P ω m n hmn x).real A
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
