module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Concatenation

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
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
) := by
  exact concatenate_pointToPlane

end
end DirectedPolymer.Internal
