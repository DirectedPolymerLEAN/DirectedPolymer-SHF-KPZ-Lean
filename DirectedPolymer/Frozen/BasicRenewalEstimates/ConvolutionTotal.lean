-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.ConvolutionTotal

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalKernelConvolution_summable_and_tsum : (
∀ (p : ℕ+ → ℝ), Summable p → ∀ (k m : ℕ),
  Summable (fun ℓ : ℕ =>
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
  (∑' ℓ : ℕ,
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) =
      (∑' r : ℕ+, p r) ^ k
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.renewalKernelConvolution_summable_and_tsum
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
