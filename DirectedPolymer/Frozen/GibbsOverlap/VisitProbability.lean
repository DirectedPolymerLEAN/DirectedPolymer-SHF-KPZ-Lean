-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FiniteVolume.OverlapProviders.VisitProbability

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

theorem polymerVisitProbability_normalization_and_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ k : Set.Icc m N,
    Summable (fun y : LatticeSite d =>
      polymerVisitProbability p w m N hmN x hFinite k y) ∧
    (∑' y : LatticeSite d,
      polymerVisitProbability p w m N hmN x hFinite k y) = 1 ∧
    ∀ y : LatticeSite d,
      0 ≤ polymerVisitProbability p w m N hmN x hFinite k y ∧
      polymerVisitProbability p w m N hmN x hFinite k y ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GibbsOverlap.polymerVisitProbability_normalization_and_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
