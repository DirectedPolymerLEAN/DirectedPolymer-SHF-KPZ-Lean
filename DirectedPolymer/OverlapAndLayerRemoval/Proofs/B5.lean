module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsComparison
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsUniform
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

set_option maxHeartbeats 650000 in

theorem weightedMean_neg_log_expectation_le_expected_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
  (hLaw : ∀ i, IdentDistrib (ξ i) id P ν),
  let Y := fun i η => (normalizedDisorderWeight ν β hExp (ξ i η)).val
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  let q : ι → Ω → ℝ := fun i η => π i * Y i η / Z η
  let R : Ω → ℝ := fun η => ∑' i, q i η ^ 2
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
    HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2)) ∧
  Integrable R P ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  0 ≤ -(∫ η, Real.log (Z η) ∂P) ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ ε + C * (∫ η, R η ∂P)
) :=
by
  intro ν _ b hb hAbs hB ε hε hTwo
  have hcont := continuousOn_cgf_zero_endpoint ν b hB
  obtain ⟨s,_,hsup⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb.le) hcont.abs
  let M := |cgf id ν s|
  have hc (t) (ht : t ∈ Set.Icc (0:ℝ) b) : |cgf id ν t| ≤ M := hsup ht
  obtain ⟨H,a,hH,ha,hmo⟩ := weights_uniform_moments hb (abs_nonneg _) hAbs hB hc
  obtain ⟨B,hb',hcomp⟩ := weights_uniform_comparison hB hc hε hTwo
  let K := (1+16*H)*B
  have hk : 0 < K := mul_pos (by positivity) (zero_lt_one.trans_le hb')
  refine ⟨K / a ^ 3,by positivity,?_⟩
  intro β hβ
  have hExp := integrable_exp_mul_of_nonneg_of_le (X := id) hB hβ.1 hβ.2
  refine ⟨hExp,?_⟩
  intro ι _ Ω _ P _ π hp hs ξ hi hlaw Y Z q R
  let F := fun r => Real.exp (β*r - cgf id ν β)
  have hm : Measurable F := ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hf : Integrable F ν ∧ (∫ r, F r ∂ν) = 1 :=
    (normalizedDisorderWeight_mean_one ν β hExp).2
  have hy (i) : IdentDistrib (Y i) F P ν := (hlaw i).comp hm
  have hy' (i) : IdentDistrib (fun η => Y i η ^ (2/3 : ℝ)) (fun r => F r ^ (2/3 : ℝ)) P ν :=
    (hy i).comp (measurable_id.pow_const _)
  obtain ⟨hui,hub,hlow⟩ := hmo β hβ
  obtain ⟨hz,hr,hge⟩ := expected_overlap_after_reweighting_ge P π hp hs Y
    (fun _ => Eventually.of_forall fun _ => Real.exp_pos _)
    (fun i => (hy i).integrable_iff.mpr hf.1) (fun i => (hy i).integral_eq.trans hf.2)
  obtain ⟨X,hxm,hxp,hxi,hx1,hx2,hxb,hxy⟩ := hcomp β hβ
  obtain ⟨hl,h0,hupper⟩ := weights_comparison hp hs hi hlaw hε hb' hm
    (fun _ => Real.exp_pos _) hf.1 hf.2 hui hub hxm hxp hxi hx1 hx2 hxb hxy
  refine ⟨hz,hr,hl,h0,hupper.trans (add_le_add le_rfl ?_)⟩
  have hR := hge a ha.le (fun i => hlow.trans_eq (hy' i).integral_eq.symm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (div_pos hk (pow_pos ha 3)).le)
  change K * _ ≤ K / a ^ 3 * (a ^ 3 * _)
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos ha 3).ne']

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
