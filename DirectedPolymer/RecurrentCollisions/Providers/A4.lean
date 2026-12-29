module

public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultA4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Providers
@[expose] public section

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (a : ℝ) (_ha : 0 < a) (_hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  (l2CriticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞) ∧
  (criticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞)
) := @DirectedPolymer.Internal.RecurrentCollisions.Proofs.A4

end
end DirectedPolymer.Internal.RecurrentCollisions.Providers
