module

import DirectedPolymer.FiniteVolume.OverlapProofs.VisitPartitionRatio


public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
@[expose] public section

theorem polymerVisitProbability_eq_partition_function_ratio : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (k : ℕ) (hmk : m ≤ k) (hkN : k ≤ N) (y : LatticeSite d),
    polymerVisitProbability p w m N hmN x hFinite ⟨k, hmk, hkN⟩ y =
      ((pointToPointPartitionFunction p w m k hmk x y *
        pointToPlanePartitionFunction p w k N hkN y) /
          pointToPlanePartitionFunction p w m N hmN x).toReal
) := by
  exact @visit_partition_ratio

end
end DirectedPolymer.Internal.GibbsOverlap
