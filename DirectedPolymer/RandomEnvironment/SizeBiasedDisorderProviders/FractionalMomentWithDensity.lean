module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FractionalMomentWithDensity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder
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
) := by
  exact @DirectedPolymer.Internal.SizeBiasedDisorder.Proofs.lintegral_rpow_le_of_withDensity_event

end
end DirectedPolymer.Internal.SizeBiasedDisorder
