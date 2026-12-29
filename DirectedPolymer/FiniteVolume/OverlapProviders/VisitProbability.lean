module

import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds


public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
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
) := by
  exact @visit_normalization

end
end DirectedPolymer.Internal.GibbsOverlap
