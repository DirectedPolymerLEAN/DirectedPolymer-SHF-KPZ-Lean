-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
import DirectedPolymer.FiniteVolume.Finiteness.PointToPlane

set_option autoImplicit false
open scoped ENNReal Classical
namespace DirectedPolymer
public section

theorem pointToPlanePartitionFunction_ne_top_of_finite_support : (
∀ {d : ℕ+} (p : PMF (DirectedPolymer.LatticeSite d))
    (_hSupport : p.support.Finite)
    (w : ℕ+ × DirectedPolymer.LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPlanePartitionFunction p w m n hmn x ≠ ∞
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPlanePartitionFunction_ne_top_of_finite_support
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
