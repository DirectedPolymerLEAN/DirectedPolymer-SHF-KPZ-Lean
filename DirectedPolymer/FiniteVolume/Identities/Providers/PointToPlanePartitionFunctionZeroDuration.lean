module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.ZeroDuration

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem pointToPlanePartitionFunction_zero_duration : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d),
  pointToPlanePartitionFunction p w m m le_rfl x = 1
) := by
  exact zero_duration_pointToPlane

end
end DirectedPolymer.Internal
