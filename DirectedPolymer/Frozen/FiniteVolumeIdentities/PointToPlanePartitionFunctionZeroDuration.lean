-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Providers.PointToPlanePartitionFunctionZeroDuration

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem pointToPlanePartitionFunction_zero_duration : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d),
  pointToPlanePartitionFunction p w m m le_rfl x = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPlanePartitionFunction_zero_duration
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
