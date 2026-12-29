module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.ZeroDuration

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem pointToPointPartitionFunction_zero_duration : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x y : LatticeSite d),
  pointToPointPartitionFunction p w m m le_rfl x y =
    if x = y then 1 else 0
) := by
  exact zero_duration_pointToPoint

end
end DirectedPolymer.Internal
