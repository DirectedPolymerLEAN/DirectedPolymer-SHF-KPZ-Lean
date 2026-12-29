module

public import DirectedPolymer.BasicRenewalEstimates.ConvolutionTotals

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem renewalKernelConvolution_summable_and_tsum : (
∀ (p : ℕ+ → ℝ), Summable p → ∀ (k m : ℕ),
  Summable (fun ℓ : ℕ =>
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
  (∑' ℓ : ℕ,
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) =
      (∑' r : ℕ+, p r) ^ k
) :=
by exact convolution_summable_and_tsum

end
end DirectedPolymer.Internal.BasicRenewal
