-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FiniteVolume.OverlapProviders.OverlapBounds

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

theorem conditionalOverlap_and_expectedIntervalOverlap_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    (∀ s : PathIncrements d (N - m),
      0 ≤ conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ∧
      conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ≤ 1) ∧
    0 ≤ expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ∧
    expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GibbsOverlap.conditionalOverlap_and_expectedIntervalOverlap_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
