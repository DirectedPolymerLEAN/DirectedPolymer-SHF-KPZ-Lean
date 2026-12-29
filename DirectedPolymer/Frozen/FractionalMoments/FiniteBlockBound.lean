-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Providers.FiniteBlockBound

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer
public section

theorem le_div_one_sub_of_finite_block_recursion : (
∀ (a : ℕ → ℝ) (L : ℕ) (B ρ : ℝ),
  0 < L → 0 ≤ B → 0 ≤ ρ → ρ < 1 →
  (∀ n, n < L → a n ≤ B) →
  (∀ n, L ≤ n →
    a n ≤ B + ρ *
      (Finset.range (n - L + 1)).sup'
        (Finset.nonempty_range_add_one (n := n - L)) a) →
  ∀ n, a n ≤ B / (1 - ρ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FractionalMoments.le_div_one_sub_of_finite_block_recursion
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
