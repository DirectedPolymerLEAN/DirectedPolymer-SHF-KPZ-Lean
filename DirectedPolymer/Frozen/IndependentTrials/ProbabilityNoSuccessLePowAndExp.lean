-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

import DirectedPolymer.Spine.Providers.T3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer
public section

theorem probability_no_success_le_pow_and_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P)
  (p : ℝ) (hp : ∀ i, p ≤ P.real (A i)),
  P.real (⋂ i, (A i)ᶜ) ≤ (1 - p) ^ Fintype.card ι ∧
  (1 - p) ^ Fintype.card ι ≤ Real.exp (-(Fintype.card ι : ℝ) * p)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Spine.Providers.probability_no_success_le_pow_and_exp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
