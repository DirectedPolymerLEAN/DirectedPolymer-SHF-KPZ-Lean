module

public import DirectedPolymer.FiniteVolume.Finiteness

set_option autoImplicit false
open scoped ENNReal Classical
namespace DirectedPolymer.Internal
public section

theorem pointToPointPartitionFunction_ne_top_of_finite_support : (
∀ {d : ℕ+} (p : PMF (DirectedPolymer.LatticeSite d))
    (_hSupport : p.support.Finite)
    (w : ℕ+ × DirectedPolymer.LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : DirectedPolymer.LatticeSite d)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction p w m n hmn x y ≠ ∞
) := by
  exact finiteSupport_pointToPoint

end
end DirectedPolymer.Internal
