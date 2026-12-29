module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderSupport
public import DirectedPolymer.PolymerComparisons.Providers.Support.PowerIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem A6 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 ≤ r) (hν₀ : ∀ᵐ r ∂ν, 0 ≤ r) (r : ℝ) (hr : 0 < r) (hr₁ : r < 1),
  (∫⁻ w, (ENNReal.ofReal w) ^ r ∂ν) ≤ ∫⁻ w, (ENNReal.ofReal w) ^ r ∂μ
) := by
  intro μ ν h hμ hν r hr hr'
  have hc := Real.continuous_rpow_const hr.le
  have := h.2.1
  have hi : Integrable (fun x : ℝ => x^r) ν := by
    apply ((integrable_const (1:ℝ)).add h.2.2.2.1).mono' hc.aestronglyMeasurable
    filter_upwards [hν] with x hx
    change ‖x^r‖ ≤ 1 + x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    rcases le_total x 1 with hx' | hx'
    · exact (Real.rpow_le_one hx hx' hr.le).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le hx' hr'.le).trans (by linarith)
  obtain ⟨hi',hle⟩ := compare_on_support h (S := Set.Ici 0) zero_le_one hμ hν hi.neg
    (closed_support_line (Real.concaveOn_rpow hr.le hr'.le).neg hc.neg)
  have h1 : Integrable (fun x : ℝ => x^r) μ := by simpa only [neg_neg] using hi'.neg
  rw [positive_power_integral_real hμ r hr.le h1, positive_power_integral_real hν r hr.le hi]
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hle
  exact ENNReal.ofReal_le_ofReal hle

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
