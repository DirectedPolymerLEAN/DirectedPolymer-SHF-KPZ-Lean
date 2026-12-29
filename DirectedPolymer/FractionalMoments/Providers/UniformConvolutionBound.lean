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
theorem le_div_one_sub_tsum_of_renewal_convolution_inequality : (
∀ (a : ℕ → ℝ) (q : ℕ+ → ℝ) (B : ℝ),
  0 ≤ B → (∀ r, 0 ≤ q r) → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ B +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  ∀ n, a n ≤ B / (1 - ∑' r : ℕ+, q r)
) := @renewal_convolution_uniform_bound

end
end DirectedPolymer.Internal.FractionalMoments
