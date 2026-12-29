module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderSupport
public import DirectedPolymer.PolymerComparisons.Providers.Support.PowerIntegral
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem A5 : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 ≤ r) (hν₀ : ∀ᵐ r ∂ν, 0 ≤ r) (r : ℝ) (hr : 1 ≤ r),
  (∫⁻ w, (ENNReal.ofReal w) ^ r ∂μ) ≤ ∫⁻ w, (ENNReal.ofReal w) ^ r ∂ν
) := by
  intro μ ν h hμ hν r hr
  by_cases ht : (∫⁻ w, (ENNReal.ofReal w) ^ r ∂ν) = ∞
  · rw [ht]; exact le_top
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hn : 0 ≤ᵐ[ν] fun x : ℝ => x^r := hν.mono fun x hx => Real.rpow_nonneg hx _
  have hc := Real.continuous_rpow_const hr'
  have hi : Integrable (fun x : ℝ => x^r) ν := by
    rw [positive_power_integral hν r hr'] at ht
    exact ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr ht)⟩
  obtain ⟨hi',hle⟩ := compare_on_support h (S := Set.Ici 0) zero_le_one hμ hν hi
    (closed_support_line (convexOn_rpow hr) hc)
  rw [positive_power_integral_real hμ r hr' hi', positive_power_integral_real hν r hr' hi]
  exact ENNReal.ofReal_le_ofReal hle

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
