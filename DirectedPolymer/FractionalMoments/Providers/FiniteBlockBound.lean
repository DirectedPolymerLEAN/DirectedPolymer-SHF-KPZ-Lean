module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Proofs.NumericalBounds

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- Assembly of the exact author-approved statement from its ordinary proof helper. -/
theorem le_div_one_sub_of_finite_block_recursion : (
∀ (a : ℕ → ℝ) (L : ℕ) (B ρ : ℝ),
  0 < L → 0 ≤ B → 0 ≤ ρ → ρ < 1 →
  (∀ n, n < L → a n ≤ B) →
  (∀ n, L ≤ n →
    a n ≤ B + ρ *
      (Finset.range (n - L + 1)).sup'
        (Finset.nonempty_range_add_one (n := n - L)) a) →
  ∀ n, a n ≤ B / (1 - ρ)
) := @finite_block_uniform_bound

end
end DirectedPolymer.Internal.FractionalMoments
