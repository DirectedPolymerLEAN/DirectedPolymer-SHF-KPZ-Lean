-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.RenewalMassBound

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalMassFunction_nonneg_and_le_one : (
∀ (K : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i, Summable (K i)) →
  (∀ i, (∑' r : ℕ+, K i r) ≤ 1) →
  ∀ (m n : ℕ) (hmn : m ≤ n),
    0 ≤ renewalMassFunction K m n hmn ∧ renewalMassFunction K m n hmn ≤ 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.renewalMassFunction_nonneg_and_le_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
