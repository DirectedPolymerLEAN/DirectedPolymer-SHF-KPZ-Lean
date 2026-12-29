module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma ratio_sum_toReal {ι : Type*} {q : ι → ℝ≥0∞} (h : (∑' i, q i) ≠ ∞) :
    HasSum (fun i => (q i).toReal) (∑' i, q i).toReal := by
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h)]
  exact ENNReal.hasSum_toReal h

section
variable {ι : Type*} [Countable ι] {Ω : Type*} {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hFG : Indep F G P)
  {q : ι → Ω → ℝ≥0∞} (hq : ∀ i, Measurable[F] (q i))
  (h1 : ∀ᵐ η ∂P, (∑' i, q i η) = 1)
include hF hG hFG hq h1

omit [IsProbabilityMeasure P] in
/-- Average over the future before summing over endpoints. Only independence
of the two sigma fields is used, not independence among the future values. -/
lemma ratio_mixture_setIntegral {Z : ι → Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hZ : ∀ i, Measurable[G] (Z i)) (hc : ∀ i, (∫⁻ η, Z i η ∂P) = c)
    (s : Set Ω) (hs : MeasurableSet[F] s) :
    (∫⁻ η in s, ∑' i, q i η * Z i η ∂P) = ∫⁻ _ in s, c ∂P := by
  have hs₀ := hF s hs
  have hprod (i : ι) : (∫⁻ η in s, q i η * Z i η ∂P) =
      c * ∫⁻ η in s, q i η ∂P := by
    rw [← lintegral_indicator hs₀]
    simp_rw [Set.indicator_mul_left]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hF hG hFG ((hq i).indicator hs) (hZ i), hc i, mul_comm, lintegral_indicator hs₀]
  calc
    _ = ∑' i, ∫⁻ η in s, q i η * Z i η ∂P :=
      lintegral_tsum (fun i => (((hq i).mono hF le_rfl).mul
        ((hZ i).mono hG le_rfl)).aemeasurable.restrict)
    _ = ∑' i, c * ∫⁻ η in s, q i η ∂P := tsum_congr hprod
    _ = c * ∫⁻ η in s, ∑' i, q i η ∂P := by
      rw [ENNReal.tsum_mul_left, lintegral_tsum
        (fun i => ((hq i).mono hF le_rfl).aemeasurable.restrict)]
    _ = _ := by
      rw [← lintegral_const_mul c
        (Measurable.tsum (fun i => (hq i).mono hF le_rfl))]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae h1] with η hη
      rw [hη, mul_one]

variable {Y : ι → Ω → ℝ} {μ : Measure ℝ}
  (hY : ∀ i, Measurable[G] (Y i)) (hl : ∀ i, μ = P.map (Y i))
include hY hl

lemma ratio_mixture_nonneg {g : ℝ → ℝ} (hg : Integrable g μ) (hg₀ : 0 ≤ᵐ[μ] g) :
    ∃ U : Ω → ℝ, (∀ᵐ η ∂P, HasSum (fun i => (q i η).toReal * g (Y i η)) (U η)) ∧
      Integrable U P ∧ P[U | F] =ᵐ[P] fun _ => ∫ y, g y ∂μ := by
  let Z := fun i η => ENNReal.ofReal (hg.1.mk g (Y i η))
  let T := fun η => ∑' i, q i η * Z i η
  let c := ENNReal.ofReal (∫ y, g y ∂μ)
  have hZ (i : ι) : Measurable[G] (Z i) :=
    (hg.1.measurable_mk.comp (hY i)).ennreal_ofReal
  have hT : Measurable T := Measurable.tsum fun i =>
    ((hq i).mono hF le_rfl).mul ((hZ i).mono hG le_rfl)
  have hc (i : ι) : (∫⁻ η, Z i η ∂P) = c := by
    calc
      _ = ∫⁻ y, ENNReal.ofReal (hg.1.mk g y) ∂μ := by
        have he := lintegral_map hg.1.measurable_mk.ennreal_ofReal ((hY i).mono hG le_rfl)
          (μ := P)
        rw [← hl i] at he
        exact he.symm
      _ = ∫⁻ y, ENNReal.ofReal (g y) ∂μ :=
        lintegral_congr_ae (hg.1.ae_eq_mk.symm.fun_comp ENNReal.ofReal)
      _ = c := (ofReal_integral_eq_lintegral_ofReal hg hg₀).symm
  have hs := ratio_mixture_setIntegral hF hG hFG hq h1 hZ hc
  have ht : (∫⁻ η, T η ∂P) ≠ ∞ := by
    have hu := hs Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at hu
    exact hu.trans_ne ENNReal.ofReal_ne_top
  have he : (fun _ => c) =ᵐ[P] condLExp F P T :=
    ae_eq_condLExp hF P T measurable_const (fun s hs' => (hs s hs').symm)
  refine ⟨fun η => (T η).toReal, ?_, integrable_toReal_of_lintegral_ne_top hT.aemeasurable ht, ?_⟩
  · have hval (i : ι) : ∀ᵐ η ∂P, (Z i η).toReal = g (Y i η) := by
      apply ae_of_ae_map ((hY i).mono hG le_rfl).aemeasurable
        (p := fun y => (ENNReal.ofReal (hg.1.mk g y)).toReal = g y)
      rw [← hl i]
      filter_upwards [hg.1.ae_eq_mk,hg₀] with y hy hy₀
      rw [← hy, ENNReal.toReal_ofReal hy₀]
    filter_upwards [ae_all_iff.mpr hval, ae_lt_top' hT.aemeasurable ht] with η hη hf
    have hsum := ratio_sum_toReal (q := fun i => q i η * Z i η) hf.ne
    simpa only [ENNReal.toReal_mul, hη] using hsum
  · filter_upwards [toReal_condLExp F hT.aemeasurable ht, he] with η hη hcη
    exact hη.symm.trans ((congrArg ENNReal.toReal hcη.symm).trans
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hg₀)))

lemma ratio_mixture {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∃ U : Ω → ℝ, (∀ᵐ η ∂P, HasSum (fun i => (q i η).toReal * g (Y i η)) (U η)) ∧
      Integrable U P ∧ P[U | F] =ᵐ[P] fun _ => ∫ y, g y ∂μ := by
  have hn : (0 : ℝ → ℝ) ≤ᵐ[μ] fun y => |g y| + g y :=
    Eventually.of_forall fun y => neg_le_iff_add_nonneg.mp (neg_le_abs (g y))
  obtain ⟨U, hU, hiU, hcU⟩ := ratio_mixture_nonneg hF hG hFG hq h1 hY hl
    (hg.abs.add hg) hn
  obtain ⟨V, hV, hiV, hcV⟩ := ratio_mixture_nonneg hF hG hFG hq h1 hY hl
    hg.abs (Eventually.of_forall fun y => abs_nonneg _)
  refine ⟨U - V, ?_, hiU.sub hiV, ?_⟩
  · filter_upwards [hU,hV] with η hu hv
    simpa only [Pi.add_apply, Pi.sub_apply, mul_add, add_sub_cancel_left] using hu.sub hv
  · filter_upwards [condExp_sub hiU hiV F, hcU, hcV] with η he hu hv
    rw [he, Pi.sub_apply, hu, hv]
    simp only [Pi.add_apply, integral_add hg.abs hg, add_sub_cancel_left]

end

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
