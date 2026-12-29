-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProviders.FractionalMomentWithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
set_option linter.unusedVariables false
public section

theorem lintegral_rpow_le_of_withDensity_event : (
∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : Ω → ℝ≥0∞) (hD : AEMeasurable D P)
  (hMean : (∫⁻ η, D η ∂P) = 1)
  (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (A : Set Ω) (hA : MeasurableSet A),
  let Ptilde : Measure Ω := P.withDensity D
  IsProbabilityMeasure Ptilde ∧
    (∫⁻ η, (D η) ^ θ ∂P) ≤ (P A) ^ (1 - θ) + (Ptilde Aᶜ) ^ θ
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SizeBiasedDisorder.lintegral_rpow_le_of_withDensity_event
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
