-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FreeEnergy.LimitProviders.TemperatureMonotonicity

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyLimits.normalizedFreeEnergy_le_of_temperature_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
