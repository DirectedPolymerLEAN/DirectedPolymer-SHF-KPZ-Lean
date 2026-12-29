module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.Frozen.CollisionSecondMoments.NormalizedDisorderWeightVariance
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section



/-- First use the variance at half the endpoint to normalize at the endpoint.
Fatou's lemma on the squared centered weights then gives the weak inequality
and the doubled exponential moment, even at the edge of the moment domain. -/
lemma endpoint_of_variance_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b : ℝ) (hb : 0 < b) (G : ℝ≥0∞) (hG : 0 < G) (hfin : G < ∞)
    (hbelow : ∀ t : ℝ, 0 ≤ t → t < b →
      ∃ e : Integrable (fun r : ℝ => Real.exp (t * r)) ν,
        normalizedDisorderWeightVariance ν t e * G < 1) :
    Integrable (fun r : ℝ => Real.exp (2 * b * r)) ν ∧
    ∃ e : Integrable (fun r : ℝ => Real.exp (b * r)) ν,
      normalizedDisorderWeightVariance ν b e * G ≤ 1 := by
  have hdiv (v : ℝ≥0∞) : v ≤ 1 / G ↔ v * G ≤ 1 :=
    ENNReal.le_div_iff_mul_le (Or.inl hG.ne') (Or.inl hfin.ne)
  have hbound : 1 / G < ∞ := ENNReal.div_lt_top ENNReal.one_ne_top hG.ne'
  obtain ⟨eh, hh⟩ := hbelow (b / 2) (by positivity) (half_lt_self hb)
  have eb := (normalizedDisorderWeight_second_moment_and_variance ν _ eh).2.1.mp
    (((hdiv _).mpr hh.le).trans_lt hbound).ne
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at eb
  have hc : Tendsto (cgf id ν) (𝓝[<] b) (𝓝 (cgf id ν b)) :=
    (PredictiveOverlapAndSecondMoments.continuousOn_cgf_zero_endpoint ν b eb b
      ⟨hb.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hb)
  let F (t r : ℝ) := ENNReal.ofReal ((Real.exp (t * r - cgf id ν t) - 1) ^ 2)
  have hm (t : ℝ) : Measurable (F t) := by
    unfold F
    fun_prop
  have hlim (r : ℝ) : Tendsto (fun t => F t r) (𝓝[<] b) (𝓝 (F b r)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
    exact ENNReal.tendsto_ofReal
      ((((ht.mul_const r).sub hc).rexp.sub_const 1).pow 2)
  have he : ∀ᶠ t in 𝓝[<] b, (∫⁻ r, F t r ∂ν) ≤ 1 / G := by
    filter_upwards [Ico_mem_nhdsLT hb] with t ht
    obtain ⟨et, h⟩ := hbelow t ht.1 ht.2
    exact (hdiv _).mpr h.le
  have hfatou : normalizedDisorderWeightVariance ν b eb ≤ 1 / G := by
    calc
      _ = ∫⁻ r, liminf (fun t => F t r) (𝓝[<] b) ∂ν :=
        lintegral_congr_ae (ae_of_all _ fun r => (hlim r).liminf_eq.symm)
      _ ≤ liminf (fun t => ∫⁻ r, F t r ∂ν) (𝓝[<] b) := lintegral_liminf_le hm
      _ ≤ 1 / G := liminf_le_of_frequently_le' he.frequently
  exact ⟨(normalizedDisorderWeight_second_moment_and_variance ν b eb).2.1.mp
    (hfatou.trans_lt hbound).ne, eb, (hdiv _).mp hfatou⟩

end
end DirectedPolymer.Internal.FreeEnergyAndL2
