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
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open Set

/- Adapted from the Path Overlap project's TemperatureMonotonicity/MomentContinuity. -/
theorem exp_mul_norm_le_endpoint_dominator {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) B)
    (x : ℝ) : ‖Real.exp (t * x)‖ ≤ 1 + Real.exp (B * x) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total x 0 with hx | hx
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hx)).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hx)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem continuousOn_cgf_zero_endpoint (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (B : ℝ) (hB : Integrable (fun x : ℝ => Real.exp (B * x)) ν) :
    ContinuousOn (cgf id ν) (Icc (0 : ℝ) B) := by
  have hdom : Integrable (fun x : ℝ => 1 + Real.exp (B * x)) ν :=
    (integrable_const (1 : ℝ)).add hB
  have hc : ContinuousOn (fun t : ℝ => ∫ x : ℝ, Real.exp (t * x) ∂ν)
      (Icc (0 : ℝ) B) := by
    apply continuousOn_of_dominated (bound := fun x : ℝ => 1 + Real.exp (B * x))
    · intro t _ht
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
    · intro t ht
      exact Eventually.of_forall (exp_mul_norm_le_endpoint_dominator ht)
    · exact hdom
    · exact Eventually.of_forall fun x =>
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  change ContinuousOn (fun t : ℝ => Real.log (∫ x : ℝ, Real.exp (t * x) ∂ν)) _
  apply hc.log
  intro t ht
  exact (mgf_pos (integrable_exp_mul_of_nonneg_of_le hB ht.1 ht.2)).ne'


theorem small_ratio (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (ha : 0 < a)
    (hExpA : Integrable (fun r : ℝ => Real.exp (a*r)) ν)
    (G : ℝ≥0∞) (hG : G < ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧
      ∀ β ∈ Icc 0 b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β*r)) ν,
        normalizedDisorderWeightVariance ν β hExp * G ≤ 1/2 ∧
        normalizedDisorderWeightVariance ν β hExp * G ≤ ENNReal.ofReal ε / 2 := by
  let F (t : ℝ) := Real.exp (cgf id ν (2*t) - 2*cgf id ν t) - 1
  have hc := continuousOn_cgf_zero_endpoint ν a hExpA
  have hc₁ : ContinuousOn (cgf id ν) (Icc 0 (a/2)) :=
    hc.mono (Icc_subset_Icc le_rfl (by linarith))
  have hc₂ : ContinuousOn (fun t => cgf id ν (2*t)) (Icc 0 (a/2)) := by
    refine hc.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcF : ContinuousOn (fun t => F t * G.toReal) (Icc 0 (a/2)) :=
    by
      have ht : ContinuousOn (fun t => cgf id ν (2*t) - 2*cgf id ν t) (Icc 0 (a/2)) :=
        hc₂.sub (continuousOn_const.mul hc₁)
      exact ((Real.continuous_exp.comp_continuousOn ht).sub continuousOn_const).mul continuousOn_const
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp
    (hcF 0 ⟨le_rfl, by positivity⟩) (min (1/2) (ε/2)) (by positivity)
  refine ⟨min (δ/2) (a/2), by positivity, min_le_right _ _, ?_⟩
  intro β hβ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ.2
  have hβa : β ≤ a := by linarith
  have hExp := integrable_exp_mul_of_nonneg_of_le (X := id) hExpA hβ.1 hβa
  refine ⟨hExp, ?_⟩
  have h' := h (x := β) ⟨hβ.1,h₂⟩ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hβ.1]; linarith)
  have h0 : F 0 = 0 := by simp [F]
  rw [Real.dist_eq, h0, zero_mul, sub_zero] at h'
  have hle := le_min_iff.mp ((le_abs_self _).trans h'.le)
  rw [(normalizedDisorderWeight_second_moment_and_variance ν β hExp).2.2
    (integrable_exp_mul_of_nonneg_of_le (X := id) hExpA (by linarith [hβ.1] : 0 ≤ 2*β)
      (by linarith))]
  have he : ENNReal.ofReal (F β) * G = ENNReal.ofReal (F β * G.toReal) := by
    rw [mul_comm (F β), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hG.ne, mul_comm]
  change ENNReal.ofReal (F β) * G ≤ _ ∧ ENNReal.ofReal (F β) * G ≤ _
  rw [he]
  constructor
  · simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hle.1
  · simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hle.2

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
