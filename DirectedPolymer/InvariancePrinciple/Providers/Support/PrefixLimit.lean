module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.PrefixSum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

lemma prefix_limit {ι : Type} (q : ℕ → ι → ℝ) (r f : ι → ℝ) (C : ℝ)
    (hb : ∀ a, |f a| ≤ C)
    (hq : ∀ k, HasSum (q k) 1) (hr : HasSum r 1)
    (hp : ∀ k a, 0 ≤ q k a)
    (u : ℕ → ℝ) (v : ℝ) (hu : ∀ k, HasSum (fun i => f i * q k i) (u k))
    (hv : HasSum (fun i => f i * r i) v)
    (ht : Tendsto (fun k => ∑' i, ENNReal.ofReal |q k i - r i|) atTop (𝓝 0)) :
    (∀ k, |u k| ≤ C) ∧ Tendsto u atTop (𝓝 v) := by
  constructor
  · intro k
    have h : ‖u k‖ ≤ C*1 := (hu k).norm_le_of_bounded ((hq k).mul_left C) (fun i =>
      by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp k i)]
         exact mul_le_mul_of_nonneg_right (hb i) (hp k i))
    simpa using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have h' := h.const_mul C
  rw [ENNReal.toReal_zero,mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun k => dist_nonneg) ?_
  intro k
  have hs : Summable (fun i => |q k i - r i|) := ((hq k).sub hr).summable.abs
  have h0 : 0 ≤ ∑' i, |q k i - r i| := tsum_nonneg fun _ => abs_nonneg _
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) hs,ENNReal.toReal_ofReal h0,dist_eq_norm]
  refine ((hu k).sub hv).norm_le_of_bounded (hs.hasSum.mul_left C) ?_
  intro i
  simp only [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)

variable {d : ℕ+}
lemma transfer_prefix (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ)
    (w : ℕ+ × LatticeSite d → ℝ) (hp : ∀ i, 0 ≤ w i)
    (hz : ∀ N, 0 < weightedPathExpectation p w x N (fun _ => 1)) (F : (ℕ → LatticeSite d) → ℝ)
    (hi : ∀ N, Integrable (fun b => F b * along x N w b) (referenceWalkIncrementLaw p))
    (hi1 : ∀ N, Integrable (fun b => 1 * along x N w b) (referenceWalkIncrementLaw p))
    (hc : ∀ b c, (∀ i, i < n → b i = c i) → F b = F c)
    (R : Measure (ℕ → LatticeSite d)) [IsProbabilityMeasure R] (hiR : Integrable F R)
    (C : ℝ) (hb : ∀ b, |F b| ≤ C)
    (ht : Tendsto (fun k => ∑' a : PathIncrements d (n-0), ENNReal.ofReal
      |(ENNReal.ofReal (polymerExpectation p w x (n+k) ((cyl n a).indicator (fun _ => 1)))).toReal -
        (R (cyl n a)).toReal|) atTop (𝓝 0)) :
    (∀ k, |polymerExpectation p w x (n+k) F| ≤ C) ∧
      Tendsto (fun k => polymerExpectation p w x (n+k) F) atTop (𝓝 (∫ b, F b ∂R)) := by
  refine prefix_limit _ _ (fun a => F (fill n a)) C (fun _ => hb _) ?_ ?_ (fun k a => ENNReal.toReal_nonneg)
    _ _ (fun k => weighted_sum p x n (n+k) w hp (hz _) F (hi _) hc) (law_sum n R F hiR hc) ht
  · intro k
    have h := weighted_sum p x n (n+k) w hp (hz _) (fun _ => 1) (hi1 _) (fun _ _ _ => rfl)
    simpa only [one_mul,polymerExpectation,div_self (hz _).ne'] using h
  · simpa only [one_mul,integral_const,probReal_univ,one_smul] using
      law_sum n R (fun _ => 1) (integrable_const _) (fun _ _ _ => rfl)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
