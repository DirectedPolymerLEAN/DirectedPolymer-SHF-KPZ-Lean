module

public import DirectedPolymer.FreeEnergy.LimitProofs.TemperatureMonotonicity


public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section
theorem normalizedFreeEnergy_le_of_temperature_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β₁ β₂ : ℝ) (_hβ₁ : 0 ≤ β₁) (_hβ : β₁ ≤ β₂)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  normalizedFreeEnergy p ν β₂ hExp₂ hAbs ≤
    normalizedFreeEnergy p ν β₁ hExp₁ hAbs
) := by
  exact normalizedFreeEnergy_le_of_temperature_le_proof

end
end DirectedPolymer.Internal.FreeEnergyLimits
