-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Providers.PolymerMeasureEndpointProbability

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem polymerMeasure_endpoint_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x y : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  (PMF.map
    (fun a : PathIncrements d (N - m) =>
      pathPosition m N x a ⟨N, hmN, le_rfl⟩)
    (polymerMeasure p w m N hmN x hFinite)) y =
    pointToPointPartitionFunction p w m N hmN x y /
      pointToPlanePartitionFunction p w m N hmN x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.polymerMeasure_endpoint_probability
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
