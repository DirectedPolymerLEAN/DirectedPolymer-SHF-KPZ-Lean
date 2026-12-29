module

public import DirectedPolymer.Foundations.ReferencePathProbability
public import DirectedPolymer.Foundations.PathWeight
public import Mathlib.Basic.ENNReal.Real

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

@[expose] public section

/-- Reference path probability multiplied by its strictly positive environmental path weight. -/
noncomputable def unnormalizedPolymerWeight {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) : ℝ≥0∞ :=
  referencePathProbability p a * ENNReal.ofReal (pathWeight w m n hmn x a).val

end
end DirectedPolymer
