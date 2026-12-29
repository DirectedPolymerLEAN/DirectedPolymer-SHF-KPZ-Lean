module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenPositivity
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


lemma constant_weight_variance (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hc : ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (β : ℝ) :
    ∃ e : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
      normalizedDisorderWeightVariance ν β e = 0 := by
  obtain ⟨c,hc⟩ := hc
  have he : Integrable (fun r : ℝ => Real.exp (β * r)) ν := by
    apply (integrable_const (Real.exp (β * c))).congr
    filter_upwards [hc] with r hr using by simp [hr]
  have hc' : id =ᵐ[ν] (fun _ : ℝ => c) := hc
  have hlog (t : ℝ) : cgf id ν t = t * c := by
    rw [cgf, mgf_congr hc']
    exact cgf_const c
  refine ⟨he, ?_⟩
  unfold normalizedDisorderWeightVariance
  rw [lintegral_eq_zero_iff' _ |>.mpr]
  · filter_upwards [hc] with r hr
    simp [normalizedDisorderWeight, hlog, hr]
  · exact (by fun_prop : Measurable _).aemeasurable

lemma variance_at_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (e : Integrable (fun r : ℝ => Real.exp (0 * r)) ν) :
    normalizedDisorderWeightVariance ν 0 e = 0 := by
  simp [normalizedDisorderWeightVariance, normalizedDisorderWeight]

lemma threshold_pos_of_finite_green {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hG : referenceWalkCollisionGreenFunction p < ∞)
    (a : ℝ) (ha : 0 < a) (he : Integrable (fun r : ℝ => Real.exp (a * r)) ν) :
    0 < l2CriticalInverseTemperature p ν := by
  obtain ⟨b,hb,_,h⟩ := PredictiveOverlapAndSecondMoments.small_ratio ν a ha he
    (referenceWalkCollisionGreenFunction p) hG 1 zero_lt_one
  obtain ⟨e,hb',_⟩ := h b ⟨hb.le,le_rfl⟩
  apply (ENNReal.ofReal_pos.mpr hb).trans_le
  apply le_sSup
  refine ⟨⟨b,hb.le⟩,e,ENNReal.ofReal_eq_coe_nnreal hb.le,hb'.trans ?_⟩
  simpa only [div_eq_mul_inv, one_mul, inv_one] using ENNReal.inv_le_inv.mpr (show (1 : ℝ≥0∞) ≤ 2 by norm_num)

lemma above_threshold : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hgt : l2CriticalInverseTemperature p ν < ENNReal.ofReal β),
  1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
) := by
  intro d p ν _ β e hlt
  have hb := ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt)
  by_contra! h
  exact hlt.not_ge (le_sSup ⟨⟨β, hb.le⟩, e, ENNReal.ofReal_eq_coe_nnreal hb.le, h⟩)

end
end DirectedPolymer.Internal.FreeEnergyAndL2
