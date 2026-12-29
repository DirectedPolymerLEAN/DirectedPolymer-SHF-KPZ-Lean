module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.Frozen.CollisionSecondMoments.NormalizedDisorderWeightVariance
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.StrictCumulant
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


/-- Move the right endpoint of the cumulant chord first, then the left.
Only the first move needs to be strict, so the lower parameter may vanish. -/
lemma variance_order : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  let v₁ := normalizedDisorderWeightVariance ν β₁ hExp₁
  let v₂ := normalizedDisorderWeightVariance ν β₂ hExp₂
  v₁ ≤ v₂ ∧
  ((¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) → β₁ < β₂ → v₁ ≠ ∞ → v₁ < v₂)
) := by
  intro ν _ s t hs hst et
  dsimp only
  rcases hst.eq_or_lt with rfl | hst
  · exact ⟨le_rfl, fun _ h => (lt_irrefl _ h).elim⟩
  by_cases htop : normalizedDisorderWeightVariance ν t et = ∞
  · rw [htop]
    exact ⟨le_top, fun _ _ hv => lt_top_iff_ne_top.mpr hv⟩
  have es := integrable_exp_mul_of_nonneg_of_le (X := id) et hs hst.le
  have ht : 0 < t := hs.trans_lt hst
  have et₂ := (normalizedDisorderWeight_second_moment_and_variance ν t et).2.1.mp htop
  have es₂ := integrable_exp_mul_of_nonneg_of_le (X := id) et₂
    (show 0 ≤ 2 * s by linarith) (by linarith)
  rw [(normalizedDisorderWeight_second_moment_and_variance ν s es).2.2 es₂,
    (normalizedDisorderWeight_second_moment_and_variance ν t et).2.2 et₂]
  have hc := Critical2DKPZ.GaussianConvexity.convexOn_cgf_integrableExpSet ν id
  have ht₂ : t < 2 * t := by linarith
  have hright : (cgf id ν (2*t) - cgf id ν s) / (2*t - s) ≤
      (cgf id ν (2*t) - cgf id ν (2*s)) / (2*t - 2*s) := by
    rcases hs.eq_or_lt with h | h
    · simp [← h]
    exact hc.secant_mono_aux3 es et₂ (by linarith) (by linarith)
  constructor
  · have h := (hc.secant_mono_aux2 es et₂ hst ht₂).trans hright
    rw [← mul_sub, ← div_div, div_le_div_iff_of_pos_right (sub_pos.mpr hst)] at h
    exact ENNReal.ofReal_le_ofReal ((sub_le_sub_iff_right (1 : ℝ)).mpr
      (Real.exp_le_exp.mpr (by linarith only [h])))
  intro hn _ _
  have hc' := Critical2DKPZ.GaussianConvexity.strictConvexOn_cgf_integrableExpSet ν id hn
  have h := (hc'.secant_strict_mono_aux2 es et₂ hst ht₂).trans_le hright
  rw [← mul_sub, ← div_div, div_lt_div_iff_of_pos_right (sub_pos.mpr hst)] at h
  have hzero : (0 : ℝ) ∈ integrableExpSet id ν := by
    change Integrable (fun r : ℝ => Real.exp (0 * r)) ν
    simp
  have hpos := hc'.secant_strict_mono_aux2 hzero et₂ ht ht₂
  rw [cgf_zero, sub_zero, sub_zero, sub_zero, sub_zero, ← div_div,
    div_lt_div_iff_of_pos_right ht] at hpos
  apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by linarith only [hpos])))).mpr
  exact (sub_lt_sub_iff_right (1 : ℝ)).mpr (Real.exp_lt_exp.mpr (by linarith only [h]))

end
end DirectedPolymer.Internal.FreeEnergyAndL2
