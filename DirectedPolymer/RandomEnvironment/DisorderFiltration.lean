module

public import DirectedPolymer.Foundations.LatticeSite
public import Mathlib.Probability.Process.Filtration

/-! The sigma fields of all environment coordinates at times up to n. -/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- The sigma fields of all environment coordinates at times up to n. -/
def disorderFiltration {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := ⨆ (j : ℕ+ × LatticeSite d) (_ : j.1.val ≤ n),
    MeasurableSpace.comap (ω j) (borel ℝ)
  mono' := by
    intro i n hin
    exact iSup_le fun j => iSup_le fun hj =>
      le_iSup_of_le j (le_iSup_of_le (hj.trans hin) le_rfl)
  le' n := iSup_le fun j => iSup_le fun _ => (hMeas j).comap_le

end
end DirectedPolymer
