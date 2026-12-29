-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

import DirectedPolymer.Spine.Providers.T5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer
public section

theorem probability_some_target_missed_by_independent_samples : (
∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {κ : Type w} [Fintype κ] (A : κ → Set (X × Y)) (hA : ∀ j, MeasurableSet (A j))
  (k : ℕ) (b : ℝ),
  (μ.prod (Measure.pi (fun _ : Fin k => ν))).real
    {z | ∃ j, ∀ i, (z.1, z.2 i) ∉ A j} ≤
    (∑ j, μ.real {x | ν.real {y | (x, y) ∈ A j} ≤ b}) +
      (Fintype.card κ : ℝ) * Real.exp (-(k : ℝ) * b)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Spine.Providers.probability_some_target_missed_by_independent_samples
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
