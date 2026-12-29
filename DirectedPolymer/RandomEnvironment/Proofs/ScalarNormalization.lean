module

public import DirectedPolymer.RandomEnvironment.AnnealedFreeEnergy
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal
public section

theorem scalar_normalization (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    annealedFreeEnergy ν β = (cgf id ν β : EReal) ∧
    Integrable (fun r => (normalizedDisorderWeight ν β hExp r).val) ν ∧
    (∫ r, (normalizedDisorderWeight ν β hExp r).val ∂ν) = 1 := by
  have hpos : 0 < mgf id ν β := mgf_pos hExp
  constructor
  · unfold annealedFreeEnergy
    rw [← ofReal_integral_eq_lintegral_ofReal hExp
      (Filter.Eventually.of_forall fun r => (Real.exp_pos (β * r)).le)]
    exact ENNReal.log_ofReal_of_pos hpos
  constructor
  · change Integrable (fun r => Real.exp (β * r - cgf id ν β)) ν
    simp_rw [Real.exp_sub]
    exact hExp.div_const _
  · change (∫ r, Real.exp (β * r - cgf id ν β) ∂ν) = 1
    simp_rw [Real.exp_sub]
    rw [integral_div, exp_cgf (X := id) (μ := ν) (t := β) hExp]
    exact div_self hpos.ne'

end
end DirectedPolymer.Internal
