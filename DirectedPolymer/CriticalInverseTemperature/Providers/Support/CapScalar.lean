module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.ScalarOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section


open FreeEnergyLimits

/- A single-coordinate comparison. The crossing and the mean-one identity come
from ScalarOrder and ScalarNormalization. As in the paper's SingleCrossing
argument, the correction below the cap has mean zero after integration. -/

private lemma cap_single_crossing {x y z a : ℝ} (h : 0 ≤ (x - y) * (z - x)) :
    (if z ≤ a then x - y else 0) ≤ min x a - min y a := by
  split
  next hza =>
    rcases le_or_gt x a with hx | hx
    · rw [min_eq_left hx]
      exact sub_le_sub_left (min_le_left y a) _
    · have hxy : x ≤ y := by
        by_contra! hy
        exact (mul_neg_of_pos_of_neg (sub_pos.mpr hy)
          (sub_neg.mpr (hza.trans_lt hx))).not_ge h
      rw [min_eq_right hx.le, min_eq_right (hx.le.trans hxy), sub_self]
      exact sub_nonpos.mpr hxy
  next hza =>
    apply sub_nonneg.mpr
    rcases le_or_gt a x with hx | hx
    · rw [min_eq_right hx]
      exact min_le_right y a
    · have hyx : y ≤ x := by
        by_contra! hy
        exact (mul_neg_of_neg_of_pos (sub_neg.mpr hy)
          (sub_pos.mpr (hx.trans (lt_of_not_ge hza)))).not_ge h
      exact min_le_min_right a hyx

private lemma cap_lintegral_le_of_crossing (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : ∀ r, 0 ≤ f r) (hg₀ : ∀ r, 0 ≤ g r)
    (he : (∫ r, f r ∂ν) = ∫ r, g r ∂ν)
    (z : ℝ) (hc : ∀ r, 0 ≤ (f r - g r) * (z - f r)) (a : ℝ≥0∞) :
    (∫⁻ r, min (ENNReal.ofReal (g r)) a ∂ν) ≤ ∫⁻ r, min (ENNReal.ofReal (f r)) a ∂ν := by
  by_cases ha : a = ⊤
  · simp only [ha, min_eq_left le_top]
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg₀),
      ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf₀), he]
  let c := a.toReal
  have hc₀ : 0 ≤ c := ENNReal.toReal_nonneg
  have hf' : Integrable (fun r => min (f r) c) ν := hf.inf (integrable_const _)
  have hg' : Integrable (fun r => min (g r) c) ν := hg.inf (integrable_const _)
  have hpoint (r : ℝ) := cap_single_crossing (a := c) (hc r)
  have hmin : (∫ r, min (g r) c ∂ν) ≤ ∫ r, min (f r) c ∂ν := by
    by_cases hz : z ≤ c
    · have h := integral_mono (hf.sub hg) (hf'.sub hg')
        (fun r => by simpa only [Pi.sub_apply, ite_eq_left hz] using hpoint r)
      simp only [Pi.sub_apply] at h
      rw [integral_sub hf hg, he, sub_self, integral_sub hf' hg'] at h
      exact sub_nonneg.mp h
    · apply integral_mono hg' hf'
      intro r
      exact sub_nonneg.mp (by simpa only [ite_eq_right hz] using hpoint r)
  have h := ENNReal.ofReal_le_ofReal hmin
  rw [ofReal_integral_eq_lintegral_ofReal hg'
        (Eventually.of_forall fun r => le_min (hg₀ r) hc₀),
      ofReal_integral_eq_lintegral_ofReal hf'
        (Eventually.of_forall fun r => le_min (hf₀ r) hc₀)] at h
  simpa only [ENNReal.ofReal_min, c, ENNReal.ofReal_toReal ha] using h

lemma cap_affine_exp_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (a : ℝ≥0∞) :
    (∫⁻ r, min (ENNReal.ofReal (C + D * Real.exp (β₂ * r - cgf id ν β₂))) a ∂ν) ≤
      ∫⁻ r, min (ENNReal.ofReal (C + D * Real.exp (β₁ * r - cgf id ν β₁))) a ∂ν := by
  rcases eq_or_lt_of_le h₁₂ with rfl | hlt
  · exact le_rfl
  let u := (cgf id ν β₂ - cgf id ν β₁) / (β₂ - β₁)
  let v := Real.exp (β₁ * u - cgf id ν β₁)
  have norm (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
      Integrable (fun r => Real.exp (β * r - cgf id ν β)) ν ∧
      (∫ r, Real.exp (β * r - cgf id ν β) ∂ν) = 1 := (scalar_normalization ν β hExp).2
  have hY₁ := norm β₁ hExp₁
  have hY₂ := norm β₂ hExp₂
  apply cap_lintegral_le_of_crossing ν
    ((integrable_const C).add (hY₁.1.const_mul D))
    ((integrable_const C).add (hY₂.1.const_mul D))
    (fun r => add_nonneg hC (mul_nonneg hD (Real.exp_pos _).le))
    (fun r => add_nonneg hC (mul_nonneg hD (Real.exp_pos _).le)) _ (C + D * v)
  · intro r
    have h := exp_weights_one_crossing (ℓ₁ := cgf id ν β₁) (ℓ₂ := cgf id ν β₂) h₁ hlt r
    simp only [Pi.add_apply, add_sub_add_left_eq_sub, ← mul_sub]
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg hD hD) h
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const C) (hY₁.1.const_mul D),
      integral_add (integrable_const C) (hY₂.1.const_mul D),
      integral_const_mul, integral_const_mul, hY₁.2, hY₂.2]

end
end DirectedPolymer.Internal.CriticalInverseTemperature
