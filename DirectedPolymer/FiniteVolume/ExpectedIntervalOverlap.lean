module

public import DirectedPolymer.FiniteVolume.PolymerVisitProbability
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

/-- Mean overlap of two independent horizon-N polymer paths on [a,b]. -/
noncomputable def expectedIntervalOverlap {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (_hab : a ≤ b) (hbN : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    ∑' y : LatticeSite d,
      (polymerVisitProbability p w m N hmN x hFinite
        ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩ y) ^ 2) /
    ((Finset.Icc a b).card : ℝ)

end
end DirectedPolymer
