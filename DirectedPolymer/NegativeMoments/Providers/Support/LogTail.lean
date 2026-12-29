module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartAnalytic
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.FirstCrossings.A2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

lemma tail_integral {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0∞} (hm : AEMeasurable X P) {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (M : ℝ) (ht : ∀ y : ℝ, 0 < y →
      P {z | ENNReal.ofReal y < X z} ≤ ENNReal.ofReal (Real.exp (-y) + Real.exp (-r * y) * M)) :
    (∫⁻ z, X z ^ q ∂P) < ∞ := by
  have hlim : Tendsto (fun x : ℝ => x ^ (q*2) * (Real.exp (-x) + Real.exp (-r*x) * M))
      atTop (𝓝 0) := by
    have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q*2) 1 one_pos
    have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q*2) r hr
    simpa only [neg_mul, one_mul, zero_mul, add_zero, mul_add, ← mul_assoc] using
      h₁.add (h₂.mul_const M)
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (inv_pos.mpr hq)).eventually (hlim.eventually (gt_mem_nhds one_pos)))
  refine StrongDisorderGap.Proofs.lintegral_lt_top_of_power_tail_bound P _ (hm.pow_const q)
    (max 1 a) (-2) (lt_of_lt_of_le one_pos (le_max_left _ _)) (by norm_num) ?_
  intro t ht'
  have ht0 : 0 < t := one_pos.trans ((max_lt_iff.mp ht').1)
  let y := t ^ q⁻¹
  have hy : 0 < y := Real.rpow_pos_of_pos ht0 _
  have he : y ^ q = t := Real.rpow_inv_rpow ht0.le hq.ne'
  refine (measure_mono ?_).trans ((ht y hy).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro z hz
    change ENNReal.ofReal t < X z ^ q at hz
    exact lt_of_not_ge fun h => hz.not_ge
      ((ENNReal.rpow_le_rpow h hq.le).trans_eq (by rw [ENNReal.ofReal_rpow_of_nonneg hy.le hq.le, he]))
  · have h : y ^ (q*2) * (Real.exp (-y) + Real.exp (-r*y) * M) < 1 :=
      ha t (max_lt_iff.mp ht').2.le
    rw [Real.rpow_mul hy.le, he] at h
    change _ ≤ t ^ (-(2:ℝ))
    rw [Real.rpow_neg ht0.le]
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht0 (2:ℝ))).mpr h.le |>.trans_eq (mul_one _)

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
