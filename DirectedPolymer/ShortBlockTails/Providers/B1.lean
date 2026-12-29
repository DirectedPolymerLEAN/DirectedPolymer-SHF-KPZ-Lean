module

public import DirectedPolymer.ShortBlockTails.Proofs.Event

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem probability_blockPartitionFunctionExceedanceEvent_le : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m s k : ℕ) (Λ : Finset (LatticeSite d)) (u : ℝ) (hu : 0 < u),
  let A := blockPartitionFunctionExceedanceEvent p ν β hExp ω m s k Λ (ENNReal.ofReal u)
  NullMeasurableSet A P ∧ P.real A ≤ (k : ℝ) * (Λ.card : ℝ) / u
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.probability_blockPartitionFunctionExceedanceEvent_le

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
