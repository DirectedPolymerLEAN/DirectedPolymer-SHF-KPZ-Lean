-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import DirectedPolymer.BasicRenewalEstimates.Providers.NonpositiveTilt

open scoped BigOperators
namespace DirectedPolymer
public section

theorem summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos : (
∀ (p : ℕ+ → ℝ), (∀ r, 0 ≤ p r) → Summable p → (0 < ∑' r : ℕ+, p r) →
  ∀ (b : ℝ), b ≤ 0 →
    Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r) ∧
    0 < ∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.BasicRenewal.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
