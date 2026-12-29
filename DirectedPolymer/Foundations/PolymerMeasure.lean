module

public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionPositive
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

@[expose] public section

/-- Polymer probability law on finite prefixes, defined when the total partition function is finite. -/
noncomputable def polymerMeasure {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m n hmn x ≠ ∞) :
    PMF (PathIncrements d (n - m)) :=
  PMF.normalize (fun a : PathIncrements d (n - m) =>
      unnormalizedPolymerWeight p w m n hmn x a)
    (by
      rw [← pointToPlanePartitionFunction_eq_tsum]
      exact ne_of_gt (pointToPlanePartitionFunction_pos p w m n hmn x))
    (by
      rw [← pointToPlanePartitionFunction_eq_tsum]
      exact hFinite)

end
end DirectedPolymer
