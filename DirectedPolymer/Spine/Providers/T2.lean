module

public import DirectedPolymer.Spine.Proofs.Trials

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem probability_no_success_le_exp_neg_sum : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P),
  P.real (⋂ i, (A i)ᶜ) ≤ Real.exp (-(∑ i, P.real (A i)))
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.probability_no_success_le_exp_neg_sum

end
end DirectedPolymer.Internal.Spine.Providers
