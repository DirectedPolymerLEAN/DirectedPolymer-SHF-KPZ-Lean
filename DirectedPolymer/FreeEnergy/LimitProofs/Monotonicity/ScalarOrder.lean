module

public import DirectedPolymer.RandomEnvironment.Proofs.ScalarNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A scalar comparison for normalized exponential weights. The proof uses
one crossing of the two weights and their common mean one. It requires only
an absolute first moment and the two displayed exponential moments. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

lemma affine_pos {C D y : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D)
    (hy : 0 < y) : 0 < C + D * y := by
  rcases eq_or_lt_of_le hD with rfl | hD'
  · simpa only [zero_mul, add_zero] using hCD
  · exact add_pos_of_nonneg_of_pos hC (mul_pos hD' hy)

lemma affine_log_one_crossing {C D u v a : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a)
    (hcross : 0 ≤ (u - v) * (a - u)) :
    (D / (C + D * a)) * (u - v) ≤
      Real.log (C + D * u) - Real.log (C + D * v) := by
  have hU := affine_pos hC hD hCD hu
  have hV := affine_pos hC hD hCD hv
  have hA := affine_pos hC hD hCD ha
  have hlo : ((C + D * u) - (C + D * v)) / (C + D * u) ≤
      Real.log (C + D * u) - Real.log (C + D * v) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hU hV)
    rw [Real.log_div hU.ne' hV.ne'] at h
    convert h using 1
    field_simp
  have hfrac : (D / (C + D * a)) * (u - v) ≤
      ((C + D * u) - (C + D * v)) / (C + D * u) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hA hU]
    have h := mul_nonneg (sq_nonneg D) hcross
    nlinarith only [h]
  exact hfrac.trans hlo

lemma exp_weights_one_crossing {β₁ β₂ ℓ₁ ℓ₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) (x : ℝ) :
    let a := (ℓ₂ - ℓ₁) / (β₂ - β₁)
    0 ≤ (Real.exp (β₁ * x - ℓ₁) - Real.exp (β₂ * x - ℓ₂)) *
      (Real.exp (β₁ * a - ℓ₁) - Real.exp (β₁ * x - ℓ₁)) := by
  intro a
  have hdiff : 0 < β₂ - β₁ := sub_pos.mpr hβ
  have ha : (β₂ - β₁) * a = ℓ₂ - ℓ₁ := by
    dsimp only [a]
    exact mul_div_cancel₀ _ hdiff.ne'
  rcases le_total x a with hx | hx
  · apply mul_nonneg
    · apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hx hdiff.le
      linarith only [ht, ha]
    · exact sub_nonneg.mpr (Real.exp_le_exp.mpr
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hx hβ₁) ℓ₁))
  · apply mul_nonneg_of_nonpos_of_nonpos
    · apply sub_nonpos.mpr
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hx hdiff.le
      linarith only [ht, ha]
    · exact sub_nonpos.mpr (Real.exp_le_exp.mpr
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hx hβ₁) ℓ₁))

lemma affine_exp_log_abs_bound {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D) (s : ℝ) :
    |Real.log (C + D * Real.exp s)| ≤ |Real.log (C + D)| + |s| := by
  have hpos := affine_pos hC hD hCD (Real.exp_pos s)
  have hE : 1 ≤ Real.exp |s| := Real.one_le_exp (abs_nonneg s)
  have he : Real.exp s ≤ Real.exp |s| := Real.exp_le_exp.mpr (le_abs_self s)
  have hupper : C + D * Real.exp s ≤ (C + D) * Real.exp |s| := by
    calc C + D * Real.exp s ≤ C * Real.exp |s| + D * Real.exp |s| :=
          add_le_add (le_mul_of_one_le_right hC hE) (mul_le_mul_of_nonneg_left he hD)
      _ = _ := (add_mul _ _ _).symm
  have hE' : Real.exp (-|s|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg s))
  have he' : Real.exp (-|s|) ≤ Real.exp s := Real.exp_le_exp.mpr (neg_abs_le s)
  have hlower : (C + D) * Real.exp (-|s|) ≤ C + D * Real.exp s := by
    calc (C + D) * Real.exp (-|s|) = C * Real.exp (-|s|) + D * Real.exp (-|s|) := add_mul _ _ _
      _ ≤ _ := add_le_add (mul_le_of_le_one_right hC hE') (mul_le_mul_of_nonneg_left he' hD)
  have hup := Real.log_le_log hpos hupper
  rw [Real.log_mul hCD.ne' (Real.exp_pos _).ne', Real.log_exp] at hup
  have hlo := Real.log_le_log (mul_pos hCD (Real.exp_pos _)) hlower
  rw [Real.log_mul hCD.ne' (Real.exp_pos _).ne', Real.log_exp] at hlo
  apply abs_le.mpr
  constructor
  · linarith only [hlo, neg_abs_le (Real.log (C + D))]
  · exact hup.trans (add_le_add (le_abs_self _) le_rfl)

lemma integrable_affine_exp_log (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν) (β ℓ C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D) :
    Integrable (fun r => Real.log (C + D * Real.exp (β * r - ℓ))) ν := by
  have hbound : Integrable (fun r : ℝ => |Real.log (C + D)| + |β * r - ℓ|) ν :=
    (integrable_const _).add (((hAbs.mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun r => (Real.norm_eq_abs r).le)).const_mul β).sub (integrable_const ℓ)).abs
  have hm : Measurable (fun r : ℝ => C + D * Real.exp (β * r - ℓ)) := by fun_prop
  apply hbound.mono' hm.log.aestronglyMeasurable
  exact Eventually.of_forall fun r => (Real.norm_eq_abs _).trans_le
    (affine_exp_log_abs_bound hC hD hCD _)

lemma integral_affine_normalized_exp_antitone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hCD : 0 < C + D) :
    (∫ r, Real.log (C + D * Real.exp (β₂ * r - cgf id ν β₂)) ∂ν) ≤
      ∫ r, Real.log (C + D * Real.exp (β₁ * r - cgf id ν β₁)) ∂ν := by
  rcases eq_or_lt_of_le hβ with rfl | hβ
  · exact le_rfl
  · let a := (cgf id ν β₂ - cgf id ν β₁) / (β₂ - β₁)
    let u := Real.exp (β₁ * a - cgf id ν β₁)
    let k := D / (C + D * u)
    have hY₁ := (DirectedPolymer.Internal.scalar_normalization ν β₁ hExp₁).2
    have hY₂ := (DirectedPolymer.Internal.scalar_normalization ν β₂ hExp₂).2
    change Integrable (fun r => Real.exp (β₁ * r - cgf id ν β₁)) ν ∧
      (∫ r, Real.exp (β₁ * r - cgf id ν β₁) ∂ν) = 1 at hY₁
    change Integrable (fun r => Real.exp (β₂ * r - cgf id ν β₂)) ν ∧
      (∫ r, Real.exp (β₂ * r - cgf id ν β₂) ∂ν) = 1 at hY₂
    have hL₁ := integrable_affine_exp_log ν hAbs β₁ (cgf id ν β₁) C D hC hD hCD
    have hL₂ := integrable_affine_exp_log ν hAbs β₂ (cgf id ν β₂) C D hC hD hCD
    have hp (r : ℝ) : k * (Real.exp (β₁ * r - cgf id ν β₁) -
        Real.exp (β₂ * r - cgf id ν β₂)) ≤
        Real.log (C + D * Real.exp (β₁ * r - cgf id ν β₁)) -
          Real.log (C + D * Real.exp (β₂ * r - cgf id ν β₂)) :=
      affine_log_one_crossing hC hD hCD (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
        (exp_weights_one_crossing hβ₁ hβ r)
    have h := integral_mono ((hY₁.1.sub hY₂.1).const_mul k) (hL₁.sub hL₂) hp
    simp only [Pi.sub_apply] at h
    rw [integral_const_mul, integral_sub hY₁.1 hY₂.1, hY₁.2, hY₂.2,
      sub_self, mul_zero, integral_sub hL₁ hL₂] at h
    exact sub_nonneg.mp h

end
end DirectedPolymer.Internal.FreeEnergyLimits
