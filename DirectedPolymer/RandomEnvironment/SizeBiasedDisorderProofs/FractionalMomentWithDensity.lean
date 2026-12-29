module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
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
  intro Ω instΩ P instP D hD hMean θ hθ hθ1 A hA
  dsimp only
  refine ⟨probability_withDensity P D hMean, ?_⟩
  have hpow (B : Set Ω) :
      (∫⁻ η in B, (D η) ^ θ ∂P) ≤
      (∫⁻ η in B, D η ∂P) ^ θ * (P B) ^ (1 - θ) := by
    simpa only [ENNReal.one_rpow, mul_one, lintegral_const,
      Measure.restrict_apply_univ, one_mul] using
      (ENNReal.lintegral_mul_norm_pow_le
        (hD.mono_measure Measure.restrict_le_self)
        (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) (P.restrict B))
        hθ.le (sub_nonneg.mpr hθ1.le) (add_sub_cancel θ 1))
  have hmass : (∫⁻ η in A, D η ∂P) ≤ 1 := by
    rw [← hMean]
    exact setLIntegral_le_lintegral A D
  calc
    (∫⁻ η, (D η) ^ θ ∂P) =
        (∫⁻ η in A, (D η) ^ θ ∂P) + (∫⁻ η in Aᶜ, (D η) ^ θ ∂P) :=
      (lintegral_add_compl _ hA).symm
    _ ≤ (∫⁻ η in A, D η ∂P) ^ θ * (P A) ^ (1 - θ) +
        (∫⁻ η in Aᶜ, D η ∂P) ^ θ * (P Aᶜ) ^ (1 - θ) :=
      add_le_add (hpow A) (hpow Aᶜ)
    _ ≤ 1 * (P A) ^ (1 - θ) + (∫⁻ η in Aᶜ, D η ∂P) ^ θ * 1 := by
      exact add_le_add (mul_le_mul_left (ENNReal.rpow_le_one hmass hθ.le) _)
        (mul_le_mul_right (ENNReal.rpow_le_one prob_le_one
          (sub_nonneg.mpr hθ1.le)) _)
    _ = (P A) ^ (1 - θ) + (P.withDensity D Aᶜ) ^ θ := by
      rw [one_mul, mul_one, withDensity_apply D hA.compl]

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
