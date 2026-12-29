module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Proofs.PowerSums

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- Assembly of the exact author-approved statement from its ordinary proof helper. -/
theorem rpow_sum_abs_le_sum_rpow_abs : (
∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) (γ : ℝ),
  0 < γ → γ ≤ 1 →
  Real.rpow (∑ i ∈ s, |f i|) γ ≤ ∑ i ∈ s, Real.rpow |f i| γ
) := @finite_sum_rpow_abs

end
end DirectedPolymer.Internal.FractionalMoments
