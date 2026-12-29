module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
open scoped BigOperators ENNReal

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Subadditivity of a positive power below one for a finite nonnegative sum. -/
theorem rpow_finset_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, (a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hq, le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans (add_le_add le_rfl ih)

/-- The fractional-power bound for an arbitrary extended nonnegative sum.
No finiteness or summability hypothesis is needed. -/
theorem rpow_tsum_le {ι : Type*} (a : ι → ℝ≥0∞)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑' i, a i) ^ q ≤ ∑' i, (a i) ^ q := by
  classical
  calc
    (∑' i, a i) ^ q = (⨆ s : Finset ι, ∑ i ∈ s, a i) ^ q :=
      congrArg (fun z : ℝ≥0∞ => z ^ q) ENNReal.tsum_eq_iSup_sum
    _ = ⨆ s : Finset ι, (∑ i ∈ s, a i) ^ q :=
      (ENNReal.orderIsoRpow q hq).map_iSup (fun s : Finset ι => ∑ i ∈ s, a i)
    _ ≤ ∑' i, (a i) ^ q :=
      iSup_le (fun s => (rpow_finset_sum_le s a q hq hq1).trans (ENNReal.sum_le_tsum s))

end
end DirectedPolymer.Internal.FreeEnergy
