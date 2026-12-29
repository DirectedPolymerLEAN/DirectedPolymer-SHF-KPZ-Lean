-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.ConvolutionMonotone

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalKernelConvolution_mono : (
∀ (K L : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i r, K i r ≤ L i r) →
  ∀ (k m n : ℕ) (hmn : m ≤ n),
    renewalKernelConvolution K k m n hmn ≤ renewalKernelConvolution L k m n hmn
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.renewalKernelConvolution_mono
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
