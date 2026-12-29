module

public import DirectedPolymer
import DirectedPolymer.FiniteVolume.Identities.EndpointProbability

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem polymerMeasure_endpoint_probability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x y : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  (PMF.map
    (fun a : PathIncrements d (N - m) =>
      pathPosition m N x a ⟨N, hmN, le_rfl⟩)
    (polymerMeasure p w m N hmN x hFinite)) y =
    pointToPointPartitionFunction p w m N hmN x y /
      pointToPlanePartitionFunction p w m N hmN x
) := by
  exact gibbs_endpoint_probability

end
end DirectedPolymer.Internal
