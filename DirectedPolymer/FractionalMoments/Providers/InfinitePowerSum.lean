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
theorem rpow_tsum_le_tsum_rpow : (
∀ {ι : Type*} (f : ι → ℝ≥0∞) (γ : ℝ),
  0 < γ → γ ≤ 1 →
  (∑' i, f i) ^ γ ≤ ∑' i, (f i) ^ γ
) := @tsum_rpow_bound

end
end DirectedPolymer.Internal.FractionalMoments
