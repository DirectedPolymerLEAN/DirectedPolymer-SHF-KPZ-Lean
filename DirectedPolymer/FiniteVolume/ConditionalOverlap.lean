module

public import DirectedPolymer.FiniteVolume.PolymerVisitProbability
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

/-- Conditional overlap of a sampled polymer path on the nonempty interval [a,b]. -/
noncomputable def conditionalOverlap {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (_hab : a ≤ b) (hbN : b ≤ N)
    (s : PathIncrements d (N - m)) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    polymerVisitProbability p w m N hmN x hFinite
      ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
        (Finset.mem_Icc.mp k.property).2.trans hbN⟩
      (pathPosition m N x s
        ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩)) /
    ((Finset.Icc a b).card : ℝ)

end
end DirectedPolymer
