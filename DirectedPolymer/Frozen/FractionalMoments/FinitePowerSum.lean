-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Providers.FinitePowerSum

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer
public section

theorem rpow_sum_abs_le_sum_rpow_abs : (
∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) (γ : ℝ),
  0 < γ → γ ≤ 1 →
  Real.rpow (∑ i ∈ s, |f i|) γ ≤ ∑ i ∈ s, Real.rpow |f i| γ
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FractionalMoments.rpow_sum_abs_le_sum_rpow_abs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
