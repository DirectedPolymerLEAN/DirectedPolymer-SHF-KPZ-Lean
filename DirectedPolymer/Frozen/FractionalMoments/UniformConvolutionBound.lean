-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Providers.UniformConvolutionBound

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer
public section

theorem le_div_one_sub_tsum_of_renewal_convolution_inequality : (
∀ (a : ℕ → ℝ) (q : ℕ+ → ℝ) (B : ℝ),
  0 ≤ B → (∀ r, 0 ≤ q r) → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ B +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  ∀ n, a n ≤ B / (1 - ∑' r : ℕ+, q r)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FractionalMoments.le_div_one_sub_tsum_of_renewal_convolution_inequality
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
