-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.WithDensity

import DirectedPolymer.ShortBlockTails.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem mul_measure_le_withDensity_of_le_on : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
  (W : Ω → ℝ≥0∞) (A : Set Ω) (hA : MeasurableSet A) (u : ℝ≥0∞),
  (∀ η ∈ A, u ≤ W η) → u * P A ≤ (P.withDensity W) A
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ShortBlockTails.Providers.mul_measure_le_withDensity_of_le_on
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
