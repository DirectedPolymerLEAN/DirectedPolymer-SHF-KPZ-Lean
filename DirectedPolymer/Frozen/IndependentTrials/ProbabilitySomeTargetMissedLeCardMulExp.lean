-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

import DirectedPolymer.Spine.Providers.T4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer
public section

theorem probability_some_target_missed_le_card_mul_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ] (A : κ → ι → Set Ω)
  (hA : ∀ j i, NullMeasurableSet (A j i) P)
  (hIndep : ∀ j, iIndepSet (A j) P)
  (p : ℝ) (hp : ∀ j i, p ≤ P.real (A j i)),
  P.real (⋃ j, ⋂ i, (A j i)ᶜ) ≤
    (Fintype.card κ : ℝ) * Real.exp (-(Fintype.card ι : ℝ) * p)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Spine.Providers.probability_some_target_missed_le_card_mul_exp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
