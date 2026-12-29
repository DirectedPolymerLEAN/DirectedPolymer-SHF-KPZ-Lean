-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Providers.PointToPlanePartitionFunctionConcatenation

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem pointToPlanePartitionFunction_concatenation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x : LatticeSite d),
  pointToPlanePartitionFunction p w m n (hmk.trans hkn) x =
    ∑' z : LatticeSite d,
      pointToPointPartitionFunction p w m k hmk x z *
        pointToPlanePartitionFunction p w k n hkn z
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPlanePartitionFunction_concatenation
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
