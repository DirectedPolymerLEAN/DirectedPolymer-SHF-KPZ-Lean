module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.FirstCrossing
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma crossing_ratio {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : MeasurableSpace Ω} (hF : F ≤ m)
    (X Y : Ω → ℝ≥0∞) (hX : ∀ᵐ ζ ∂P, X ζ ≠ ∞) (hY : ∀ᵐ ζ ∂P, Y ζ ≠ ∞)
    (hm : Measurable[m] Y) (a c : ℝ≥0∞) (ha : 0 < a) (ha' : a < ∞) (hc : 0 < c) (hc' : c ≤ 1)
    (A : Set Ω) (hmA : MeasurableSet[F] A) (hx : A ⊆ {ζ | a < X ζ})
    (G : Ω → ℝ) (he : ∀ ζ, G ζ = -min ((Y ζ).toReal / (X ζ).toReal) 1)
    (hi : Integrable G P) (hl : ∀ᵐ ζ ∂P, (P[G | F]) ζ ≤ -c.toReal) :
    P A ≤ (2/c) * P (A ∩ {ζ | a*c/2 < Y ζ}) := by
  let T := {ζ | a*c/2 < Y ζ}
  have hT : MeasurableSet[m] T := measurableSet_lt measurable_const hm
  have hct := (hc'.trans_lt ENNReal.one_lt_top).ne
  have hcR := ENNReal.toReal_pos hc.ne' hct
  have haR := ENNReal.toReal_pos ha.ne' ha'.ne
  have hle : (∫ ζ in A, G ζ ∂P) ≤ P.real A * (-c.toReal) := by
    rw [← setIntegral_condExp hF hi hmA]
    simpa only [setIntegral_const,smul_eq_mul] using
      (integral_mono_ae (integrable_condExp.integrableOn (s := A))
        (integrable_const (-c.toReal)) (ae_restrict_of_ae hl))
  have hb : (fun ζ => -(c.toReal / 2) - T.indicator (fun _ : Ω => (1:ℝ)) ζ) ≤ᵐ[P.restrict A] G := by
    filter_upwards [ae_restrict_mem (hF _ hmA), ae_restrict_of_ae hX,
      ae_restrict_of_ae hY] with ζ hz hX' hY'
    rw [he]
    by_cases hζ : ζ ∈ T
    · rw [Set.indicator_of_mem hζ]
      linarith [min_le_right ((Y ζ).toReal / (X ζ).toReal) (1:ℝ)]
    rw [Set.indicator_of_notMem hζ, sub_zero, neg_le_neg_iff]
    have hsmall : Y ζ ≤ a*c/2 := le_of_not_gt hζ
    have hsmall' := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top ha'.ne hct)
      (by norm_num : (2:ℝ≥0∞) ≠ 0)) hsmall
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hsmall'
    have hbig := (ENNReal.toReal_lt_toReal ha'.ne hX').mpr (hx hz)
    exact le_trans (min_le_left _ _) ((div_le_iff₀ (haR.trans hbig)).mpr (by nlinarith))
  have hlow := integral_mono_ae (μ := P.restrict A) (g := G) (f := fun ζ => -(c.toReal / 2) - T.indicator (fun _ : Ω => (1:ℝ)) ζ) ((integrable_const (-(c.toReal / 2))).sub
    ((integrable_const (1:ℝ)).indicator hT)) hi.integrableOn hb
  change (∫ ζ in A, -(c.toReal / 2) - T.indicator (fun _ => (1:ℝ)) ζ ∂P) ≤ _ at hlow
  rw [integral_sub (μ := P.restrict A) (integrable_const (-(c.toReal / 2))) ((integrable_const (1:ℝ)).indicator hT),
    setIntegral_indicator hT, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one] at hlow
  change P A ≤ (2/c) * P (A ∩ T)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top P A)
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) hc.ne') (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, div_mul_eq_mul_div]
  apply (le_div_iff₀ hcR).mpr
  simp only [measureReal_def] at hle hlow
  linarith

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
