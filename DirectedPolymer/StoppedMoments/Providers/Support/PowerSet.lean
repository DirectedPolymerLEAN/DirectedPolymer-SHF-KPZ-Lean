module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma power_identity {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hm : Measurable X) (hfin : ∀ᵐ ζ ∂P, X ζ ≠ ∞)
    (r : ℝ) (hr : 0 ≤ r) (hI : (∫⁻ ζ, X ζ ^ r ∂P) < ∞) :
    Integrable (fun ζ => (X ζ).toReal ^ r) P ∧
    ∀ E : Set Ω, ENNReal.ofReal (∫ ζ in E, (X ζ).toReal ^ r ∂P) = ∫⁻ ζ in E, X ζ ^ r ∂P := by
  have he : ∀ᵐ ζ ∂P, ENNReal.ofReal ((X ζ).toReal ^ r) = X ζ ^ r := by
    filter_upwards [hfin] with ζ hz
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr, ENNReal.ofReal_toReal hz]
  have hn : 0 ≤ᵐ[P] fun ζ => (X ζ).toReal ^ r :=
    ae_of_all P fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hi : Integrable (fun ζ => (X ζ).toReal ^ r) P :=
    ⟨(hm.ennreal_toReal.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ((lintegral_congr_ae he).trans_lt hI)⟩
  exact ⟨hi,fun E => (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_restrict_of_ae hn)).trans (lintegral_congr_ae (ae_restrict_of_ae he))⟩

lemma power_restart {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : MeasurableSpace Ω} (hF : F ≤ m) {X Y Z : Ω → ℝ≥0∞}
    (hx : Measurable[F] X) (hy : Measurable[m] Y) (hz : Measurable[m] Z)
    (hpos : ∀ᵐ ζ ∂P, 0 < X ζ) (hxf : ∀ᵐ ζ ∂P, X ζ ≠ ∞)
    (hyf : ∀ᵐ ζ ∂P, Y ζ ≠ ∞) (hzf : ∀ᵐ ζ ∂P, Z ζ ≠ ∞)
    {r : ℝ} (hr : 0 ≤ r)
    (ix : (∫⁻ ζ, X ζ ^ r ∂P) < ∞) (iy : (∫⁻ ζ, Y ζ ^ r ∂P) < ∞)
    (iz : (∫⁻ ζ, Z ζ ^ r ∂P) < ∞)
    (hcond : let R := fun ζ => ((Y ζ).toReal / (X ζ).toReal) ^ r
             Integrable R P ∧ ∀ᵐ ζ ∂P, (P[R | F]) ζ ≤ ∫ η, (Z η).toReal ^ r ∂P)
    {E : Set Ω} (he : MeasurableSet[F] E) :
    (∫⁻ ζ in E, Y ζ ^ r ∂P) ≤ (∫⁻ ζ in E, X ζ ^ r ∂P) * (∫⁻ ζ, Z ζ ^ r ∂P) := by
  let : MeasurableSpace Ω := m
  obtain ⟨hxI, hxE⟩ := power_identity (hx.mono hF le_rfl) hxf r hr ix
  obtain ⟨hyI, hyE⟩ := power_identity hy hyf r hr iy
  have hzE := (power_identity hz hzf r hr iz).2 Set.univ
  rw [Measure.restrict_univ] at hzE
  let U := fun ζ => (X ζ).toReal ^ r
  let V := fun ζ => (Y ζ).toReal ^ r
  let R := fun ζ => ((Y ζ).toReal / (X ζ).toReal) ^ r
  let c := ∫ ζ, (Z ζ).toReal ^ r ∂P
  have hid : U * R =ᵐ[P] V := by
    filter_upwards [hpos,hxf] with ζ hp hf
    dsimp [U,V,R]
    rw [← Real.mul_rpow ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      mul_div_cancel₀ _ (ENNReal.toReal_pos hp.ne' hf).ne']
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (show StronglyMeasurable[F] U from (hx.ennreal_toReal.pow_const _).stronglyMeasurable)
    (hyI.congr hid.symm) hcond.1
  have hle : (∫ ζ in E, V ζ ∂P) ≤ ∫ ζ in E, U ζ * c ∂P := by
    rw [← setIntegral_condExp hF hyI he]
    refine integral_mono_ae integrable_condExp.integrableOn (hxI.mul_const c).integrableOn
      (ae_restrict_of_ae ?_)
    filter_upwards [condExp_congr_ae (m := F) hid,hpull,hcond.2] with ζ h1 h2 h3
    rw [← h1,h2,Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [integral_mul_const] at hle
  rw [← hyE E, ← hxE E, ← hzE, ← ENNReal.ofReal_mul
    (integral_nonneg fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
