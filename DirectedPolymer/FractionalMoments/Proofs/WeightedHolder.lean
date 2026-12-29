module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Fractional moment bounds from Hölder's inequality. Integrability of the
fractional power is proved from the two given integrability assumptions;
no separate measurability or finiteness of the underlying measure is required. -/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- An integrable nonnegative function raised to a positive power belongs to
`L^(1/θ)`. This also derives its required almost-everywhere measurability. -/
theorem memLp_rpow_of_integrable_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u : Ω → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hu : Integrable u P) (hu0 : ∀ᵐ η ∂P, 0 ≤ u η) :
    MemLp (fun η => Real.rpow (u η) θ) (ENNReal.ofReal (1 / θ)) P := by
  have h := (memLp_one_iff_integrable.mpr hu).norm_rpow_div (ENNReal.ofReal θ)
  rw [ENNReal.toReal_ofReal hθ.le] at h
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hθ] at h
  apply MemLp.ae_eq _ h
  filter_upwards [hu0] with η hη
  rw [Real.norm_of_nonneg hη]
  rfl

/-- Hölder applied to two integrable nonnegative functions with complementary
positive powers. Both product integrability and its integral estimate are obtained. -/
theorem integrable_geometric_product_and_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u v : Ω → ℝ) (θ γ : ℝ)
    (hθ : 0 < θ) (hγ : 0 < γ) (hsum : θ + γ = 1)
    (hu0 : ∀ᵐ η ∂P, 0 ≤ u η) (hv0 : ∀ᵐ η ∂P, 0 ≤ v η)
    (hu : Integrable u P) (hv : Integrable v P) :
    Integrable (fun η => (u η) ^ θ * (v η) ^ γ) P ∧
      (∫ η, (u η) ^ θ * (v η) ^ γ ∂P) ≤
        (∫ η, u η ∂P) ^ θ * (∫ η, v η ∂P) ^ γ := by
  have hpq := Real.holderConjugate_one_div hθ hγ hsum
  have := hpq.ennrealOfReal
  have hU := memLp_rpow_of_integrable_nonneg P u θ hθ hu hu0
  have hV := memLp_rpow_of_integrable_nonneg P v γ hγ hv hv0
  have hU0 : ∀ᵐ η ∂P, 0 ≤ (u η) ^ θ := hu0.mono (fun _ h => Real.rpow_nonneg h θ)
  have hV0 : ∀ᵐ η ∂P, 0 ≤ (v η) ^ γ := hv0.mono (fun _ h => Real.rpow_nonneg h γ)
  have hpowU : (fun η => ((u η) ^ θ) ^ (1 / θ)) =ᵐ[P] u := by
    filter_upwards [hu0] with η hη
    rw [← Real.rpow_mul hη, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hpowV : (fun η => ((v η) ^ γ) ^ (1 / γ)) =ᵐ[P] v := by
    filter_upwards [hv0] with η hη
    rw [← Real.rpow_mul hη, mul_one_div_cancel hγ.ne', Real.rpow_one]
  refine ⟨hU.integrable_mul hV, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hU0 hV0 hU hV
  rw [integral_congr_ae hpowU, integral_congr_ae hpowV, one_div_one_div,
    one_div_one_div] at h
  exact h

/-- The positive weight need not be normalized. The cost remains under `P`
with exponent `-γ/(1-γ)`, and fractional-power integrability is a conclusion. -/
theorem change_of_measure_bound : (
∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X g : Ω → ℝ) (γ : ℝ),
  0 < γ → γ < 1 →
  (∀ᵐ η ∂P, 0 ≤ X η) → (∀ᵐ η ∂P, 0 < g η) →
  Integrable (fun η => Real.rpow (g η) (-γ / (1 - γ))) P →
  Integrable (fun η => g η * X η) P →
  Integrable (fun η => Real.rpow (X η) γ) P ∧
  (∫ η, Real.rpow (X η) γ ∂P) ≤
    Real.rpow (∫ η, Real.rpow (g η) (-γ / (1 - γ)) ∂P) (1 - γ) *
      Real.rpow (∫ η, g η * X η ∂P) γ
) := by
  intro Ω _ P X g γ hγ hγ1 hX hg hcost hweighted
  have hθ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hu0 : ∀ᵐ η ∂P, 0 ≤ (g η) ^ (-γ / (1 - γ)) := by
    filter_upwards [hg] with η hη
    exact Real.rpow_nonneg hη.le _
  have hv0 : ∀ᵐ η ∂P, 0 ≤ g η * X η := by
    filter_upwards [hg, hX] with η hη hXη
    exact mul_nonneg hη.le hXη
  obtain ⟨hint, hbound⟩ := integrable_geometric_product_and_integral_le P
    (fun η => (g η) ^ (-γ / (1 - γ))) (fun η => g η * X η)
    (1 - γ) γ hθ hγ (sub_add_cancel 1 γ) hu0 hv0 hcost hweighted
  have hid : (fun η => ((g η) ^ (-γ / (1 - γ))) ^ (1 - γ) *
      (g η * X η) ^ γ) =ᵐ[P] (fun η => (X η) ^ γ) := by
    filter_upwards [hg, hX] with η hgη hXη
    rw [← Real.rpow_mul hgη.le, div_mul_cancel₀ _ hθ.ne',
      Real.mul_rpow hgη.le hXη, ← mul_assoc, ← Real.rpow_add hgη,
      neg_add_cancel, Real.rpow_zero, one_mul]
  exact ⟨hint.congr hid, (integral_congr_ae hid).symm ▸ hbound⟩

/-- The probability-space consequence, with exponent one handled separately. -/
theorem probability_rpow_bound : (
∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (γ : ℝ),
  0 < γ → γ ≤ 1 → (∀ᵐ η ∂P, 0 ≤ X η) → Integrable X P →
  Integrable (fun η => Real.rpow (X η) γ) P ∧
    (∫ η, Real.rpow (X η) γ ∂P) ≤ Real.rpow (∫ η, X η ∂P) γ
) := by
  intro Ω _ P _ X γ hγ hγ1 hX hint
  change Integrable (fun η => (X η) ^ γ) P ∧
    (∫ η, (X η) ^ γ ∂P) ≤ (∫ η, X η ∂P) ^ γ
  rcases lt_or_eq_of_le hγ1 with hlt | heq
  · have h := change_of_measure_bound P X (fun _ => 1) γ hγ hlt hX
      (Filter.Eventually.of_forall (fun _ => zero_lt_one))
      (by
        change Integrable (fun _ : Ω => (1 : ℝ) ^ (-γ / (1 - γ))) P
        simpa only [Real.one_rpow] using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P))
      (by simpa only [one_mul] using hint)
    change Integrable (fun η => (X η) ^ γ) P ∧
      (∫ η, (X η) ^ γ ∂P) ≤
        (∫ _ : Ω, (1 : ℝ) ^ (-γ / (1 - γ)) ∂P) ^ (1 - γ) *
          (∫ η, 1 * X η ∂P) ^ γ at h
    simpa only [Real.one_rpow, integral_const, probReal_univ, one_smul, one_mul] using h
  · subst γ
    simpa only [Real.rpow_one] using (And.intro hint (le_refl (∫ η, X η ∂P)))

end
end DirectedPolymer.Internal.FractionalMoments
