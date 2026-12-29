module

public import DirectedPolymer.Foundations.PolymerMeasure

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

/-- Probability of a visit at actual time k under the polymer law with terminal time N. -/
noncomputable def polymerVisitProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (k : Set.Icc m N) (y : LatticeSite d) : ℝ :=
  ((PMF.map (fun s : PathIncrements d (N - m) => pathPosition m N x s k)
    (polymerMeasure p w m N hmN x hFinite)) y).toReal

end
end DirectedPolymer
