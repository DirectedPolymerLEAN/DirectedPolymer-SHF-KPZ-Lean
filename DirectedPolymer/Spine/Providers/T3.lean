module

public import DirectedPolymer.Spine.Proofs.Trials

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem probability_no_success_le_pow_and_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P)
  (p : ℝ) (hp : ∀ i, p ≤ P.real (A i)),
  P.real (⋂ i, (A i)ᶜ) ≤ (1 - p) ^ Fintype.card ι ∧
  (1 - p) ^ Fintype.card ι ≤ Real.exp (-(Fintype.card ι : ℝ) * p)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.probability_no_success_le_pow_and_exp

end
end DirectedPolymer.Internal.Spine.Providers
