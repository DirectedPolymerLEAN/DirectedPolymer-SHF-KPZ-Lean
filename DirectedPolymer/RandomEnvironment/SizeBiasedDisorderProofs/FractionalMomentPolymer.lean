module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FractionalMomentWithDensity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
public section

theorem integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Ptilde : Measure Ω := sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
  let W : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x
  ∀ (θ : ℝ), 0 < θ → θ < 1 →
    ∀ A : Set Ω, MeasurableSet A →
      Integrable (fun η => Real.rpow (W η).toReal θ) P ∧
      (∫ η, Real.rpow (W η).toReal θ ∂P) ≤
        Real.rpow (P A).toReal (1 - θ) + Real.rpow (Ptilde Aᶜ).toReal θ
) := by
  intro d Ω instΩ p ν instν β hExp P instP ω hIndep hLaw m N hmN x
  dsimp only
  intro θ hθ hθ1 A hA
  let W : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x
  have hW := partitionFunction_properties p ν β hExp P ω hIndep hLaw m N hmN x
  have hbound := lintegral_rpow_le_of_withDensity_event P W hW.1 hW.2.1 θ hθ hθ1 A hA
  let : IsProbabilityMeasure (P.withDensity W) := hbound.1
  have hAfinite : (P A) ^ (1 - θ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) (measure_ne_top P A)
  have hAcfinite : (P.withDensity W Aᶜ) ^ θ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hθ.le (measure_ne_top (P.withDensity W) Aᶜ)
  have hrhs : (P A) ^ (1 - θ) + (P.withDensity W Aᶜ) ^ θ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hAfinite, hAcfinite⟩
  have hmeas : AEMeasurable (fun η => (W η) ^ θ) P := hW.1.pow_const θ
  have hfin : ∀ᵐ η ∂P, (W η) ^ θ < ⊤ :=
    hW.2.2.mono (fun η hη => ENNReal.rpow_lt_top_of_nonneg hθ.le hη.ne)
  have hint := integrable_toReal_of_lintegral_ne_top hmeas
    (ne_of_lt (lt_of_le_of_lt hbound.2 (lt_top_iff_ne_top.mpr hrhs)))
  constructor
  · simpa only [Real.rpow_eq_pow, W, ← ENNReal.toReal_rpow] using hint
  · change (∫ η, (W η).toReal ^ θ ∂P) ≤
      (P A).toReal ^ (1 - θ) + (P.withDensity W Aᶜ).toReal ^ θ
    simp_rw [ENNReal.toReal_rpow]
    rw [integral_toReal hmeas hfin]
    have hreal := ENNReal.toReal_mono hrhs hbound.2
    simpa only [ENNReal.toReal_add hAfinite hAcfinite] using hreal

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
