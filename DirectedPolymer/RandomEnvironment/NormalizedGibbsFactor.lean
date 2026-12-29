module

public import DirectedPolymer.Foundations.LatticeSite
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight

/-! Normalized Gibbs factors in a fixed finite-real environment. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- Normalized Gibbs factors in a fixed finite-real environment. -/
noncomputable def normalizedGibbsFactor {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) : ℕ+ × LatticeSite d → {s : ℝ // 0 < s} :=
  fun j => normalizedDisorderWeight ν β hExp (ω j)

end
end DirectedPolymer
