-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.TiltedKernelProbability

open scoped BigOperators
namespace DirectedPolymer
public section

theorem exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum : (
∀ (p : ℕ+ → ℝ) (b : ℝ) (hp : ∀ r, 0 ≤ p r)
  (hsum : Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r))
  (hpos : 0 < ∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r),
  (∀ r, 0 ≤ exponentiallyTiltedRenewalKernel p b hp hsum hpos r) ∧
  Summable (exponentiallyTiltedRenewalKernel p b hp hsum hpos) ∧
  (∑' r : ℕ+, exponentiallyTiltedRenewalKernel p b hp hsum hpos r) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
