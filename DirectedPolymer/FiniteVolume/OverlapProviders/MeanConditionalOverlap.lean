module

import DirectedPolymer.FiniteVolume.OverlapProofs.Expectations


public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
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
) := by
  exact @mean_overlap

end
end DirectedPolymer.Internal.GibbsOverlap
