module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.FiniteEnergy
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open Set

theorem envelopes (ν : Measure ℝ) [IsProbabilityMeasure ν] (l b : ℝ) (hl : 0 < l) (hb : l ≤ b)
    (ht : Integrable (fun r : ℝ => Real.exp ((2*b)*r)) ν)
    (hn : Integrable (fun r : ℝ => (max 0 (-r))^2) ν) :
    let Y := fun t r => Real.exp (t*r - cgf id ν t)
    ∃ U V : ℝ → ℝ, Integrable U ν ∧ Integrable V ν ∧
      ∀ t ∈ Icc l b, ∀ r, Y t r ^ 2 ≤ U r ∧ (max 0 (-Real.log (Y t r))) ^ 2 ≤ V r := by
  intro Y
  have hc : ContinuousOn (cgf id ν) (Icc l b) :=
    (continuousOn_cgf_zero_endpoint ν _ ht).mono (Icc_subset_Icc hl.le (by linarith))
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc.abs
  let M := |cgf id ν s|
  have hm : 0 ≤ M := abs_nonneg _
  let U := fun r : ℝ => (1 + Real.exp (2*b*r))*Real.exp (2*M)
  let V := fun r : ℝ => 2*(b^2*(max 0 (-r))^2 + M^2)
  have hu : Integrable U ν := ((integrable_const _).add ht).mul_const _
  have hv : Integrable V ν := ((hn.const_mul _).add (integrable_const _)).const_mul _
  refine ⟨U,V,hu,hv,?_⟩
  intro t h r
  have hx : |cgf id ν t| ≤ M := hmax h
  have h₀ : 0 ≤ t := hl.le.trans h.1
  have h₁ := h.2
  constructor
  · have hd := exp_mul_norm_le_endpoint_dominator (B := 2*b) (t := 2*t)
      (show 2*t ∈ Icc 0 (2*b) from ⟨by positivity,by linarith⟩) r
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hd
    dsimp only [Y,U]
    rw [sq,← Real.exp_add,show t*r-cgf id ν t+(t*r-cgf id ν t) =
      2*t*r + -(2*cgf id ν t) by ring, Real.exp_add]
    exact mul_le_mul hd (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1]))
      (Real.exp_pos _).le (by positivity)
  · dsimp only [Y,V]
    rw [Real.log_exp]
    have hh : 0 ≤ max 0 (-r) := le_max_left _ _
    have hb' : 0 < b := hl.trans_le hb
    have he : max 0 (-(t*r - cgf id ν t)) ≤ b * max 0 (-r) + M := by
      refine max_le (by positivity) ?_
      have hh' := mul_le_mul_of_nonneg_left (le_max_right 0 (-r)) h₀
      linarith [(abs_le.mp hx).2,mul_le_mul_of_nonneg_right h₁ hh]
    refine (pow_le_pow_left₀ (le_max_left _ _) he 2).trans ?_
    nlinarith only [sq_nonneg (b*max 0 (-r) - M)]

theorem min_excess (ν : Measure ℝ) [IsProbabilityMeasure ν] (l b : ℝ) (hl : 0 < l)
    (hb : l ≤ b) (ht : Integrable (fun r : ℝ => Real.exp ((2*b)*r)) ν)
    (hNon : ∀ a : ℝ, ¬ (∀ᵐ r ∂ν, r = a))
    (U : ℝ → ℝ) (hu : Integrable U ν)
    (hd : ∀ t ∈ Icc l b, ∀ r, Real.exp (t*r - cgf id ν t) ^ 2 ≤ U r) :
    let Y := fun t r => Real.exp (t*r - cgf id ν t)
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc l b, a ≤ ∫ r, max 0 (Y t r - 1) ∂ν := by
  intro Y
  have hc : ContinuousOn (cgf id ν) (Icc l b) :=
    (continuousOn_cgf_zero_endpoint ν _ ht).mono (Icc_subset_Icc hl.le (by linarith))
  have hcont : ContinuousOn (fun t => ∫ r, max 0 (Y t r - 1) ∂ν) (Icc l b) := by
    apply continuousOn_of_dominated (bound := U)
    · intro t _
      exact (measurable_const.max (((measurable_const.mul measurable_id).sub
        measurable_const).exp.sub measurable_const)).aestronglyMeasurable
    · intro t h
      refine Eventually.of_forall fun r => ?_
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      have hh : Y t r ^ 2 ≤ U r := hd t h r
      exact max_le ((sq_nonneg _).trans hh) (by nlinarith [sq_nonneg (Y t r-1)])
    · exact hu
    · refine Eventually.of_forall fun r => ?_
      have he : ContinuousOn (fun t => t*r - cgf id ν t) (Icc l b) :=
        (continuousOn_id.mul continuousOn_const).sub hc
      exact continuousOn_const.sup
        ((Real.continuous_exp.comp_continuousOn he).sub continuousOn_const)
  obtain ⟨t,h,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hcont
  have ht' := hl.trans_le h.1
  have he := integrable_exp_mul_of_nonneg_of_le (X := id) ht ht'.le
    (show t ≤ 2*b by linarith [h.2])
  refine ⟨_,excess_positive ν t he (Y t) (fun r => rfl) ?_,fun s hs => hmin hs⟩
  intro hall
  apply hNon (cgf id ν t / t)
  filter_upwards [hall] with r hr
  have heq : t*r - cgf id ν t = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero]; exact hr
  exact (eq_div_iff ht'.ne').mpr (by linarith)

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
