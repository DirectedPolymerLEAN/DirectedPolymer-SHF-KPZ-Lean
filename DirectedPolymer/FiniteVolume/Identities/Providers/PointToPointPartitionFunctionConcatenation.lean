module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.Concatenation

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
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
) := by
  exact concatenate_pointToPoint

end
end DirectedPolymer.Internal
