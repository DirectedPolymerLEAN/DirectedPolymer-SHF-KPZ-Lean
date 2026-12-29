-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Providers.PointToPointPartitionFunctionZeroDuration

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem pointToPointPartitionFunction_zero_duration : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x y : LatticeSite d),
  pointToPointPartitionFunction p w m m le_rfl x y =
    if x = y then 1 else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPointPartitionFunction_zero_duration
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
