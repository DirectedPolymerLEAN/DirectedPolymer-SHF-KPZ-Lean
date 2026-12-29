-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FiniteVolume.OverlapProviders.MeanConditionalOverlap

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

theorem tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    Summable (fun s : PathIncrements d (N - m) =>
      (polymerMeasure p w m N hmN x hFinite s).toReal *
        conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s) ∧
    (∑' s : PathIncrements d (N - m),
      (polymerMeasure p w m N hmN x hFinite s).toReal *
        conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s) =
      expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GibbsOverlap.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
