-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.DefectiveRenewalTotal

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalMassFunction_summable_and_tsum_of_tsum_lt_one : (
∀ (p : ℕ+ → ℝ), (∀ r, 0 ≤ p r) → Summable p →
  (∑' r : ℕ+, p r) < 1 → ∀ m : ℕ,
    Summable (fun ℓ : ℕ =>
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
    (∑' ℓ : ℕ,
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) =
        1 / (1 - ∑' r : ℕ+, p r)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.renewalMassFunction_summable_and_tsum_of_tsum_lt_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
