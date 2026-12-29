-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Providers.PointToPointPartitionFunctionConcatenation

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem pointToPointPartitionFunction_concatenation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x y : LatticeSite d),
  pointToPointPartitionFunction p w m n (hmk.trans hkn) x y =
    ∑' z : LatticeSite d,
      pointToPointPartitionFunction p w m k hmk x z *
        pointToPointPartitionFunction p w k n hkn z y
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPointPartitionFunction_concatenation
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
