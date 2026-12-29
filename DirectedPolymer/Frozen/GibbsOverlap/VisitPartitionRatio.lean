-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FiniteVolume.OverlapProviders.VisitPartitionRatio

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GibbsOverlap.polymerVisitProbability_eq_partition_function_ratio
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
