-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import DirectedPolymer.Renewal.Providers.ExponentialTilting

open scoped BigOperators
namespace DirectedPolymer
public section

/-- Exponential gap reweighting factors out of an exactly k-gap finite convolution. -/
theorem renewalKernelConvolution_exp_tilt : (
∀ (K : ℕ → ℕ+ → ℝ) (b a : ℝ) (k m n : ℕ) (hmn : m ≤ n),
  renewalKernelConvolution
    (fun i r => Real.exp (b * ((r : ℕ) : ℝ) - a) * K i r) k m n hmn =
    Real.exp (b * ((n - m : ℕ) : ℝ) - (k : ℝ) * a) *
      renewalKernelConvolution K k m n hmn
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Renewal.renewalKernelConvolution_exp_tilt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
