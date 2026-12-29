module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- A single truncation level works for all mean-one weights below the same
integrable envelope. Normalizing loses at most ε on the logarithmic scale. -/
theorem weights_truncation {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {U : ℝ → ℝ} (hu : Integrable U ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ Y : ℝ → ℝ, Measurable Y → (∀ r, 0 < Y r) →
      Integrable Y ν → (∫ r, Y r ∂ν) = 1 → (∀ r, Y r ≤ U r) →
      ∃ X : ℝ → ℝ, Measurable X ∧ (∀ r, 0 ≤ X r) ∧ Integrable X ν ∧
      (∫ r, X r ∂ν) = 1 ∧ Integrable (fun r => X r ^ 2) ν ∧
      (∫ r, X r ^ 2 ∂ν) ≤ B ∧ ∀ r, X r ≤ Real.exp ε * Y r := by
  have hcut (n : ℕ) : Integrable (fun r => min (U r) (n : ℝ)) ν :=
    hu.inf (integrable_const _)
  have ht : Tendsto (fun n : ℕ => ∫ r, min (U r) (n : ℝ) ∂ν) atTop (𝓝 (∫ r, U r ∂ν)) := by
    refine integral_tendsto_of_tendsto_of_monotone hcut hu ?_ ?_
    · exact Eventually.of_forall fun _ _ _ h => min_le_min le_rfl (Nat.cast_le.mpr h)
    · refine Eventually.of_forall fun r => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U r))] with n hn
      exact (min_eq_left hn).symm
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (show
      (∫ r, U r ∂ν) - (1 - Real.exp (-ε)) < ∫ r, U r ∂ν from
      sub_lt_self _ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)))))).exists
  let A := Real.exp ε * (n : ℝ)
  refine ⟨max 1 (A ^ 2),le_max_left _ _,?_⟩
  intro Y hym hyp hy hy1 hyu
  let V := fun r => min (Y r) (n : ℝ)
  let m := ∫ r, V r ∂ν
  have hv : Integrable V ν := hy.inf (integrable_const _)
  have hvp (r) : 0 ≤ V r := le_min (hyp r).le (Nat.cast_nonneg _)
  have hm : Real.exp (-ε) ≤ m := by
    have hl : (∫ r, Y r - V r ∂ν) ≤ ∫ r, U r - min (U r) (n : ℝ) ∂ν := by
      refine integral_mono (hy.sub hv) (hu.sub (hcut n)) ?_
      intro r
      change Y r - min (Y r) (n : ℝ) ≤ U r - min (U r) (n : ℝ)
      rcases le_total (Y r) (n : ℝ) with h|h
      · rw [min_eq_left h,sub_self]
        exact sub_nonneg.mpr (min_le_left _ _)
      · rw [min_eq_right h,min_eq_right (h.trans (hyu r))]
        exact sub_le_sub (hyu r) le_rfl
    rw [integral_sub hy hv,hy1,integral_sub hu (hcut n)] at hl
    dsimp only [m]
    linarith only [hn,hl]
  have hm0 := (Real.exp_pos _).trans_le hm
  let X := fun r => V r / m
  have hxm : Measurable X := (hym.min measurable_const).div_const _
  have hxp (r) : 0 ≤ X r := div_nonneg (hvp r) hm0.le
  have hbound (r) : X r ≤ Real.exp ε * V r := by
    calc
      _ ≤ V r / Real.exp (-ε) := div_le_div_of_nonneg_left (hvp r) (Real.exp_pos _) hm
      _ = _ := by rw [Real.exp_neg,div_inv_eq_mul,mul_comm]
  have hsq (r) : X r ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (hxp r) ((hbound r).trans (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (Real.exp_pos _).le)) _
  have hx2 : Integrable (fun r => X r ^ 2) ν := by
    refine (integrable_const (A ^ 2)).mono' (hxm.pow_const _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun r => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hsq r)
  refine ⟨X,hxm,hxp,hv.div_const _,?_,hx2,?_,fun r => (hbound r).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le)⟩
  · dsimp only [X]
    rw [integral_div]
    exact div_self hm0.ne'
  · refine (integral_mono hx2 (integrable_const (A ^ 2)) hsq).trans ?_
    rw [integral_const,probReal_univ,one_smul]
    exact le_max_right _ _

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
