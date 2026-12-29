-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FiniteVolume.OverlapProviders.ConditionalExpectation

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

theorem conditionalOverlap_eq_polymer_expectation_of_path_overlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  ∀ s : PathIncrements d (N - m),
    Summable (fun t : PathIncrements d (N - m) =>
      (polymerMeasure p w m N hmN x hFinite t).toReal *
        ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))) ∧
    conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s =
      ∑' t : PathIncrements d (N - m),
        (polymerMeasure p w m N hmN x hFinite t).toReal *
          ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GibbsOverlap.conditionalOverlap_eq_polymer_expectation_of_path_overlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
