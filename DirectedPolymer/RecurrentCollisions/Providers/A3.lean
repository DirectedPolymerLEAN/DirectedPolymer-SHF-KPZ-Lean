module

public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultA3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
  criticalInverseTemperature p ν = 0 ↔ l2CriticalInverseTemperature p ν = 0
) := @DirectedPolymer.Internal.RecurrentCollisions.Proofs.A3

end
end DirectedPolymer.Internal.RecurrentCollisions.Providers
