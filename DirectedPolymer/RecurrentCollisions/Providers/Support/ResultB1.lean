module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedDisorderWeightMeanOne
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem B1 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y := fun r => (normalizedDisorderWeight ν β hExp r).val
  let B := {r : ℝ | 1 < Y r}
  let μ := ν.tilted (fun r => β * r)
  let Δ := disorderTiltTotalVariationDistance ν β hExp
  Integrable (fun r => max (Y r - 1) 0) ν ∧
  Integrable (fun r => |Y r - 1|) ν ∧
  0 ≤ Δ ∧ Δ ≤ 1 ∧
  2 * Δ = (∫ r, |Y r - 1| ∂ν) ∧
  MeasurableSet B ∧ Δ = (μ B).toReal - (ν B).toReal ∧
  IsGreatest {t : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ t = |(μ A).toReal - (ν A).toReal|} Δ ∧
  (Δ = 0 ↔ β = 0 ∨ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
) := by
  intro ν _ β e Y B μ Δ
  obtain ⟨_,hy,hone⟩ := normalizedDisorderWeight_mean_one ν β e
  change Integrable Y ν at hy
  change (∫ r, Y r ∂ν) = 1 at hone
  let f := fun r => Y r - 1
  let u := fun r => max (f r) 0
  have hf : Integrable f ν := hy.sub (integrable_const 1)
  have hu : Integrable u ν := hf.pos_part
  have hn : ∀ r, 0 ≤ u r := fun _ => le_max_right _ _
  have h0 : 0 ≤ Δ := integral_nonneg hn
  have h1 : Δ ≤ 1 := by
    rw [← hone]
    exact integral_mono hu hy fun r => max_le (sub_le_self _ zero_le_one)
      (normalizedDisorderWeight ν β e r).property.le
  have heq : 2 * Δ = ∫ r, |f r| ∂ν := by
    have hzero : (∫ r, f r ∂ν) = 0 := by
      dsimp [f]
      rw [integral_sub hy (integrable_const _), hone]
      simp
    have key : (fun r => |f r|) = fun r => 2 * u r - f r := by
      funext r
      dsimp [u]
      rcases le_total 0 (f r) with h|h
      · rw [abs_of_nonneg h,max_eq_left h]; ring
      · rw [abs_of_nonpos h,max_eq_right h]; ring
    rw [key, integral_sub (hu.const_mul _) hf, integral_const_mul, hzero, sub_zero]
    rfl
  have hm : Measurable Y := by unfold Y normalizedDisorderWeight; fun_prop
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm
  have hdiff (A : Set ℝ) (hA : MeasurableSet A) :
      (μ A).toReal - (ν A).toReal = ∫ r in A, f r ∂ν := by
    have hlog : 0 < mgf id ν β := mgf_pos e
    have hdiv : Y = fun r => Real.exp (β*r) / ∫ t, Real.exp (β*t) ∂ν := by
      funext r
      dsimp [Y,normalizedDisorderWeight,cgf]
      rw [Real.exp_sub,Real.exp_log hlog]
      rfl
    have ha : (μ A).toReal = ∫ r in A, Y r ∂ν := by
      dsimp [μ]
      rw [tilted_apply_eq_ofReal_integral' _ hA, ← hdiv, ENNReal.toReal_ofReal]
      exact integral_nonneg fun r => (normalizedDisorderWeight ν β e r).property.le
    rw [ha]
    dsimp [f]
    rw [integral_sub hy.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hb : Δ = (μ B).toReal - (ν B).toReal := by
    rw [hdiff B hB, ← integral_indicator hB]
    change (∫ r, u r ∂ν) = _
    apply integral_congr_ae
    filter_upwards with r
    by_cases h : r ∈ B
    · rw [Set.indicator_of_mem h]
      exact max_eq_left (sub_nonneg.mpr (le_of_lt (show 1 < Y r from h)))
    · rw [Set.indicator_of_notMem h]
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  refine ⟨hu,hf.abs,h0,h1,heq,hB,hb,⟨⟨B,hB,?_⟩,?_⟩,?_⟩
  · rw [← hb,abs_of_nonneg h0]
  · rintro t ⟨A,hA,rfl⟩
    rw [hdiff A hA]
    have hi := hf.indicator hA
    rw [← integral_indicator hA, abs_le]
    constructor
    · rw [neg_le, ← integral_neg]
      have hnint : Integrable (fun r => u r - f r) ν := hu.sub hf
      have hmean : (∫ r, u r - f r ∂ν) = Δ := by
        rw [integral_sub hu hf]
        dsimp [f]
        rw [integral_sub hy (integrable_const _),hone]
        simp
        rfl
      rw [← hmean]
      apply integral_mono hi.neg hnint
      intro r
      by_cases h : r ∈ A
      · simp only [Pi.neg_apply,Set.indicator_of_mem h]; linarith only [hn r]
      · simp only [Pi.neg_apply,Set.indicator_of_notMem h,neg_zero]
        exact sub_nonneg.mpr (le_max_left _ _)
    · apply integral_mono hi hu
      intro r
      by_cases h : r ∈ A
      · rw [Set.indicator_of_mem h]; exact le_max_left _ _
      · rw [Set.indicator_of_notMem h]; exact hn r
  · constructor
    · intro hd
      by_cases hβ : β = 0
      · exact Or.inl hβ
      right
      refine ⟨cgf id ν β / β, ?_⟩
      have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν (fun r => abs_nonneg (f r))) hf.abs).mp
        (heq.symm.trans (by rw [hd,mul_zero]))
      filter_upwards [hz] with r hr
      have hh : Y r = 1 := sub_eq_zero.mp (abs_eq_zero.mp hr)
      have ht := sub_eq_zero.mp ((Real.exp_eq_one_iff _).mp hh)
      exact (eq_div_iff hβ).mpr ((mul_comm r β).trans ht)
    · intro hh
      have hy1 : Y =ᵐ[ν] (fun _ => 1) := by
        rcases hh with h|⟨c,h⟩
        · filter_upwards with r
          simp [Y,normalizedDisorderWeight,h]
        · have h' : id =ᵐ[ν] (fun _ => c) := h
          have hlog : cgf id ν β = β*c := by rw [cgf,mgf_congr h']; exact cgf_const c
          filter_upwards [h] with r hr
          simp [Y,normalizedDisorderWeight,hlog,hr]
      change (∫ r, u r ∂ν) = 0
      apply (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν hn) hu).mpr
      filter_upwards [hy1] with r hr
      simp [u,f,hr]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
