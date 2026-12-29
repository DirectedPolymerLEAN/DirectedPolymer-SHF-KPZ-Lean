module

import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds


public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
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
) := by
  exact @overlap_bounds

end
end DirectedPolymer.Internal.GibbsOverlap
