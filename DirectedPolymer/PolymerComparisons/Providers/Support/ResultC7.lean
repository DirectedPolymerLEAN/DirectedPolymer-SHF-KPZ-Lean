module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultC6
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C7 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  partitionFunctionIntegrabilityExponent p ν β₂ hExp₂ ≤
    partitionFunctionIntegrabilityExponent p ν β₁ hExp₁
) := by
  intro d p ν hn β γ hβ hβγ hg he
  exact C6 p p ν ν β γ he hg (B2 p ν β γ hβ hβγ hg)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
