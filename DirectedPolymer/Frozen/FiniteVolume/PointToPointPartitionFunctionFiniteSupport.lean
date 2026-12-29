-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PointToPointPartitionFunction
import DirectedPolymer.FiniteVolume.Finiteness.PointToPoint

set_option autoImplicit false
open scoped ENNReal Classical
namespace DirectedPolymer
public section

theorem pointToPointPartitionFunction_ne_top_of_finite_support : (
∀ {d : ℕ+} (p : PMF (DirectedPolymer.LatticeSite d))
    (_hSupport : p.support.Finite)
    (w : ℕ+ × DirectedPolymer.LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : DirectedPolymer.LatticeSite d)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction p w m n hmn x y ≠ ∞
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.pointToPointPartitionFunction_ne_top_of_finite_support
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
