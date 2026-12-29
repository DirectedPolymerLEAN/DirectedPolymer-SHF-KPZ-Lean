module

public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionSum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.ENNReal.BigOperators

set_option autoImplicit false
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal
public section

/-- Only finitely many paths contribute when the increment distribution has finite support. -/
theorem finiteSupport_pointToPlane {d : ℕ+} (p : PMF (LatticeSite d))
    (hSupport : p.support.Finite)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    pointToPlanePartitionFunction p w m n hmn x ≠ ∞ := by
  classical
  let paths : Set (PathIncrements d (n - m)) := {a | ∀ j, a j ∈ p.support}
  have hpaths : paths.Finite := Set.Finite.pi' (fun _ => hSupport)
  rw [pointToPlanePartitionFunction_eq_tsum]
  rw [tsum_eq_sum (s := hpaths.toFinset) (fun a ha => ?_)]
  · apply ENNReal.sum_ne_top.2
    intro a _
    apply ENNReal.mul_ne_top
    · exact ENNReal.prod_ne_top (fun j _ => p.apply_ne_top (a j))
    · exact ENNReal.ofReal_ne_top
  · have hzero : referencePathProbability p a = 0 := by
      by_contra hnonzero
      apply ha
      rw [Set.Finite.mem_toFinset]
      intro j
      exact (p.mem_support_iff (a j)).2
        (Finset.prod_ne_zero_iff.1 hnonzero j (Finset.mem_univ j))
    simp only [unnormalizedPolymerWeight, hzero, zero_mul]

/-- Each endpoint partition function is bounded by the total one. -/
theorem finiteSupport_pointToPoint {d : ℕ+} (p : PMF (LatticeSite d))
    (hSupport : p.support.Finite)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) :
    pointToPointPartitionFunction p w m n hmn x y ≠ ∞ := by
  exact ENNReal.ne_top_of_tsum_ne_top
    (finiteSupport_pointToPlane p hSupport w m n hmn x) y

end
end DirectedPolymer.Internal
