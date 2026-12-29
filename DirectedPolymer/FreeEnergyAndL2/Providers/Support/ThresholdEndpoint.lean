module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdOrder
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.VarianceEndpoint
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section



/-- A moment strictly beyond twice the threshold gives a right neighborhood
where the variance is represented by a continuous function of temperature. -/
lemma endpoint_product_eq_one {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
    (hc : ENNReal.ofReal b = l2CriticalInverseTemperature p ν)
    (e : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
    (hf : referenceWalkCollisionGreenFunction p < ∞)
    (hle : normalizedDisorderWeightVariance ν b e * referenceWalkCollisionGreenFunction p ≤ 1)
    (a : ℝ) (ha : 2 * b < a) (ea : Integrable (fun r : ℝ => Real.exp (a * r)) ν) :
    normalizedDisorderWeightVariance ν b e * referenceWalkCollisionGreenFunction p = 1 := by
  let G := referenceWalkCollisionGreenFunction p
  let F := fun t : ℝ => (Real.exp (cgf id ν (2 * t) - 2 * cgf id ν t) - 1) * G.toReal
  have hform (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (a / 2))
      (et : Integrable (fun r : ℝ => Real.exp (t * r)) ν) :
      normalizedDisorderWeightVariance ν t et * G = ENNReal.ofReal (F t) := by
    have e₂ := integrable_exp_mul_of_nonneg_of_le (X := id) ea
      (show 0 ≤ 2 * t by linarith [ht.1]) (by linarith [ht.2])
    rw [(normalizedDisorderWeight_second_moment_and_variance ν t et).2.2 e₂]
    unfold F
    rw [mul_comm _ G.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hf.ne, mul_comm]
  have hcgf := PredictiveOverlapAndSecondMoments.continuousOn_cgf_zero_endpoint ν a ea
  have h₁ : ContinuousOn (cgf id ν) (Set.Icc (0 : ℝ) (a / 2)) :=
    hcgf.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have h₂ : ContinuousOn (fun t => cgf id ν (2 * t)) (Set.Icc (0 : ℝ) (a / 2)) := by
    refine hcgf.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF : ContinuousOn F (Set.Icc (0 : ℝ) (a / 2)) :=
    ((Real.continuous_exp.comp_continuousOn
      (h₂.sub (continuousOn_const.mul h₁))).sub continuousOn_const).mul continuousOn_const
  by_contra hne
  have hlt := hle.lt_of_ne hne
  have hba : b < a / 2 := by linarith
  have hFb : F b < 1 := ENNReal.ofReal_lt_one.mp
    ((hform b ⟨hb.le, hba.le⟩ e).symm.trans_lt hlt)
  have hcont := hF.continuousAt (Icc_mem_nhds hb hba)
  have hev : ∀ᶠ t in 𝓝[>] b, b < t ∧ t ∈ Set.Icc (0 : ℝ) (a / 2) ∧ F t < 1 := by
    have hv : ∀ᶠ t in 𝓝 b, F t < 1 := hcont.eventually (gt_mem_nhds hFb)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hb hba),
      hv.filter_mono nhdsWithin_le_nhds] with t ht hm ht' using ⟨ht,hm,ht'⟩
  obtain ⟨t,ht,hmem,hval⟩ := hev.exists
  have et := integrable_exp_mul_of_nonneg_of_le (X := id) ea
    hmem.1 (by linarith [hmem.2])
  have hgt := above_threshold p ν t et (by
    rw [← hc]
    exact (ENNReal.ofReal_lt_ofReal_iff (hb.trans ht)).mpr ht)
  exact hgt.not_ge ((hform t hmem et).trans_lt (ENNReal.ofReal_lt_one.mpr hval)).le

end
end DirectedPolymer.Internal.FreeEnergyAndL2
