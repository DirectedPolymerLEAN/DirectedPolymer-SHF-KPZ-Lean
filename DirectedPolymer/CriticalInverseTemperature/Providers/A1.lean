module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.CapComparison
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature.Providers
@[expose] public section


theorem lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : ℝ≥0∞),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  (∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₂ hExp₂
    (fun j => ω j ζ) m n hmn x) a ∂P) ≤
    ∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₁ hExp₁
      (fun j => ω j ζ) m n hmn x) a ∂P
) := by
  exact capComparison

end
end DirectedPolymer.Internal.CriticalInverseTemperature.Providers
