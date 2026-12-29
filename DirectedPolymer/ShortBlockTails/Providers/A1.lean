module

public import DirectedPolymer.ShortBlockTails.Proofs.Event

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem mul_measure_le_withDensity_of_le_on : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
  (W : Ω → ℝ≥0∞) (A : Set Ω) (hA : MeasurableSet A) (u : ℝ≥0∞),
  (∀ η ∈ A, u ≤ W η) → u * P A ≤ (P.withDensity W) A
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.mul_measure_le_withDensity_of_le_on

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
