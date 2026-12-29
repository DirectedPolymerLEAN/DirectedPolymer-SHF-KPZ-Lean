module

public import DirectedPolymer.Spine.Proofs.Trials

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem probability_some_target_missed_le_card_mul_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ] (A : κ → ι → Set Ω)
  (hA : ∀ j i, NullMeasurableSet (A j i) P)
  (hIndep : ∀ j, iIndepSet (A j) P)
  (p : ℝ) (hp : ∀ j i, p ≤ P.real (A j i)),
  P.real (⋃ j, ⋂ i, (A j i)ᶜ) ≤
    (Fintype.card κ : ℝ) * Real.exp (-(Fintype.card ι : ℝ) * p)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.probability_some_target_missed_le_card_mul_exp

end
end DirectedPolymer.Internal.Spine.Providers
