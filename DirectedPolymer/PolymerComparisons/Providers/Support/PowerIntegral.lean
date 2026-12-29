module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma positive_power_integral {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ x, (ENNReal.ofReal x)^r ∂μ) = ∫⁻ x, ENNReal.ofReal (x^r) ∂μ :=
  lintegral_congr_ae (hμ.mono fun x hx => ENNReal.ofReal_rpow_of_nonneg hx hr)

lemma positive_power_integral_real {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (r : ℝ) (hr : 0 ≤ r) (hi : Integrable (fun x : ℝ => x^r) μ) :
    (∫⁻ x, (ENNReal.ofReal x)^r ∂μ) = ENNReal.ofReal (∫ x, x^r ∂μ) := by
  rw [positive_power_integral hμ r hr, ofReal_integral_eq_lintegral_ofReal hi]
  exact hμ.mono fun x hx => Real.rpow_nonneg hx _

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
