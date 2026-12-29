module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

/-- The square-root choice of the tilt works even when the truncated sum is zero. -/
lemma optimize (G Δ θ : ℝ) (hG : 0 ≤ G) (hd : 0 < Δ) (hd1 : Δ ≤ 1)
    (ht : 0 < θ) (ht1 : θ < 1) :
    let a := (Real.sqrt (1 + G))⁻¹
    Real.exp (θ * a ^ 2 * G / (8 * (1 - θ))) /
      Real.rpow (1 + (1 - Real.exp (-(a * Δ))) * G) θ ≤
    Real.exp (θ / (8 * (1 - θ))) * Real.rpow (2 / Δ) θ *
      Real.rpow (1 + G) (-θ / 2) := by
  intro a
  let s := Real.sqrt (1 + G)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsq : s ^ 2 = 1 + G := Real.sq_sqrt (by linarith)
  have ha : 0 < a := inv_pos.mpr hp
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hs
  have h0 : 0 ≤ a * Δ := by positivity
  have h1 : a * Δ ≤ 1 := (mul_le_of_le_one_left hd.le ha1).trans hd1
  have hex : a * Δ / 2 ≤ 1 - Real.exp (-(a * Δ)) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * Δ))
      (Real.exp_pos (-(a * Δ))).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    by_contra! hn
    nlinarith only [h, mul_pos (sub_pos.mpr hn) (show 0 < a * Δ + 1 by linarith),
      mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hl : Δ*s/2 ≤ 1 + (1 - Real.exp (-(a*Δ))) * G := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hex hG))
    change Δ * s / 2 ≤ 1 + s⁻¹ * Δ / 2 * G
    field_simp
    nlinarith only [hs, hd1, congrArg (fun r => Δ*r) hsq]
  have hk : θ * a ^ 2 * G ≤ θ := by
    rw [mul_assoc]
    apply mul_le_of_le_one_right ht.le
    change (s⁻¹)^2 * G ≤ 1
    rw [inv_pow, hsq, inv_mul_le_iff₀ (by positivity)]
    linarith
  simp only [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt _ (by linarith : 0 ≤ 1 + G),
    Real.rpow_neg (Real.sqrt_nonneg _)]
  rw [mul_assoc (Real.exp _), ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
  have heq : 2 / Δ / s = 1 / (Δ*s/2) := by field_simp
  change _ ≤ _ * (2 / Δ / s) ^ θ
  rw [heq, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, ← mul_div_assoc, mul_one]
  exact div_le_div₀ (by positivity) (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hk
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1.le)))) (by positivity)
    (Real.rpow_le_rpow (by positivity) hl ht.le)

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
