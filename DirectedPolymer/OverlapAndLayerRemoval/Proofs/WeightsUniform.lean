module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsTruncation
public import DirectedPolymer.FractionalMoments.Proofs.WeightedHolder
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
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

open PredictiveOverlapAndSecondMoments

/-- The compact-interval envelope follows the argument in
PredictiveOverlapAndSecondMoments.Proofs.Envelope, here allowing zero.
Use the extra moment at twice the endpoint only for zero error. -/
theorem weights_uniform_comparison {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b M ε : ℝ} (hb : Integrable (fun r : ℝ => Real.exp (b*r)) ν)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) b, |cgf id ν t| ≤ M)
    (hε : 0 ≤ ε) (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2*b)*r)) ν) :
    let Y := fun t r => Real.exp (t*r - cgf id ν t)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Set.Icc (0:ℝ) b,
      ∃ X : ℝ → ℝ, Measurable X ∧ (∀ r, 0 ≤ X r) ∧ Integrable X ν ∧
      (∫ r, X r ∂ν) = 1 ∧ Integrable (fun r => X r ^ 2) ν ∧
      (∫ r, X r ^ 2 ∂ν) ≤ B ∧ ∀ r, X r ≤ Real.exp ε * Y t r := by
  intro Y
  have hym (t) : Measurable (Y t) :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hy (t) (h : t ∈ Set.Icc (0:ℝ) b) :
      Integrable (Y t) ν ∧ (∫ r, Y t r ∂ν) = 1 :=
    (normalizedDisorderWeight_mean_one ν t
      (integrable_exp_mul_of_nonneg_of_le (X := id) hb h.1 h.2)).2
  rcases hε.eq_or_lt with he|he
  · subst ε
    let U := fun r : ℝ => (1 + Real.exp (2*b*r))*Real.exp (2*M)
    have hu : Integrable U ν := ((integrable_const _).add (hTwo rfl)).mul_const _
    refine ⟨max 1 (∫ r, U r ∂ν),le_max_left _ _,?_⟩
    intro t ht
    have hsq (r) : Y t r ^ 2 ≤ U r := by
      have hd := exp_mul_norm_le_endpoint_dominator (B := 2*b) (t := 2*t)
        ⟨by linarith [ht.1],by linarith [ht.2]⟩ r
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hd
      dsimp only [Y,U]
      rw [sq,← Real.exp_add,show t*r-cgf id ν t+(t*r-cgf id ν t) =
        2*t*r + -(2*cgf id ν t) by ring, Real.exp_add]
      exact mul_le_mul hd (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc t ht)).1]))
        (Real.exp_pos _).le (by positivity)
    have hi : Integrable (fun r => Y t r ^ 2) ν :=
      hu.mono' ((hym t).pow_const _).aestronglyMeasurable
        (Eventually.of_forall fun r => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hsq r))
    exact ⟨Y t,hym t,fun _ => (Real.exp_pos _).le,(hy t ht).1,(hy t ht).2,hi,
      (integral_mono hi hu hsq).trans (le_max_right _ _),fun _ => by rw [Real.exp_zero,one_mul]⟩
  · let U := fun r : ℝ => (1 + Real.exp (b*r))*Real.exp M
    have hu : Integrable U ν := ((integrable_const _).add hb).mul_const _
    obtain ⟨B,hB,hcut⟩ := weights_truncation hu he
    refine ⟨B,hB,?_⟩
    intro t ht
    refine hcut (Y t) (hym t) (fun _ => Real.exp_pos _) (hy t ht).1 (hy t ht).2 ?_
    intro r
    have hd := exp_mul_norm_le_endpoint_dominator ht r
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hd
    dsimp only [Y,U]
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul hd (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc t ht)).1]))
      (Real.exp_pos _).le (by positivity)

/-- The same integrable function bounds the negative log for every t.
Its negative exponential supplies a uniform positive lower moment. -/
theorem weights_uniform_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b M : ℝ} (hb : 0 < b) (hm : 0 ≤ M)
    (habs : Integrable (fun r : ℝ => |r|) ν)
    (hexp : Integrable (fun r : ℝ => Real.exp (b*r)) ν)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) b, |cgf id ν t| ≤ M) :
    let Y := fun t r => Real.exp (t*r - cgf id ν t)
    ∃ H a : ℝ, 0 ≤ H ∧ 0 < a ∧ ∀ t ∈ Set.Icc (0:ℝ) b,
      Integrable (fun r => max 0 (-Real.log (Y t r))) ν ∧
      (∫ r, max 0 (-Real.log (Y t r)) ∂ν) ≤ H ∧
      a ≤ ∫ r, Y t r ^ (2/3 : ℝ) ∂ν := by
  intro Y
  let L := fun r : ℝ => b * |r| + M
  let A := fun r : ℝ => Real.exp (-L r * (2/3))
  have hl : Integrable L ν := (habs.const_mul b).add (integrable_const _)
  have hn (r) : 0 ≤ L r := add_nonneg (mul_nonneg hb.le (abs_nonneg _)) hm
  have ha : Integrable A ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (hl.aemeasurable.neg.mul aemeasurable_const).exp.aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn r))
      (by norm_num))
  refine ⟨∫ r, L r ∂ν,∫ r, A r ∂ν,integral_nonneg hn,integral_exp_pos ha,?_⟩
  intro t ht
  have ht' := integrable_exp_mul_of_nonneg_of_le (X := id) hexp ht.1 ht.2
  have hy : Integrable (Y t) ν := (normalizedDisorderWeight_mean_one ν t ht').2.1
  have hlow (r) : -L r ≤ t*r - cgf id ν t := by
    dsimp only [L]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs r) ht.1,
      mul_le_mul_of_nonneg_right ht.2 (abs_nonneg r),(abs_le.mp (hc t ht)).2]
  have hu (r) : max 0 (-Real.log (Y t r)) ≤ L r := by
    dsimp only [Y]
    rw [Real.log_exp]
    exact max_le (hn r) (neg_le.mp (hlow r))
  have hui : Integrable (fun r => max 0 (-Real.log (Y t r))) ν := by
    refine hl.mono' (aemeasurable_const.max hy.aemeasurable.log.neg).aestronglyMeasurable ?_
    exact Eventually.of_forall fun r => (Real.norm_of_nonneg (le_max_left _ _)).trans_le (hu r)
  have hi : Integrable (fun r => Y t r ^ (2/3 : ℝ)) ν :=
    (FractionalMoments.probability_rpow_bound ν (Y t) (2/3) (by norm_num) (by norm_num)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hy).1
  refine ⟨hui,integral_mono hui hl hu,integral_mono ha hi ?_⟩
  intro r
  change Real.exp (-L r * (2/3)) ≤ Real.exp (t*r - cgf id ν t) ^ (2/3 : ℝ)
  rw [← Real.exp_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hlow r) (by norm_num))

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
