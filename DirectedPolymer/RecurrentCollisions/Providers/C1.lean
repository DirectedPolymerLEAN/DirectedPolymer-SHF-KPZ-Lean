module

public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultC1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Providers
@[expose] public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (_hL2 : ∀ i : Fin d.val,
    MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  referenceWalkCollisionGreenFunction p = ∞ ↔ stepDistributionSupportAffineDimension p ≤ 2
) := @DirectedPolymer.Internal.RecurrentCollisions.Proofs.C1

end
end DirectedPolymer.Internal.RecurrentCollisions.Providers
