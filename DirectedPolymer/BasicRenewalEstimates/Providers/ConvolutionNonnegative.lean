module

public import DirectedPolymer.BasicRenewalEstimates.Convolution

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem renewalKernelConvolution_nonneg : (
∀ (K : ℕ → ℕ+ → ℝ), (∀ i r, 0 ≤ K i r) →
  ∀ (k m n : ℕ) (hmn : m ≤ n), 0 ≤ renewalKernelConvolution K k m n hmn
) :=
by exact convolution_nonneg

end
end DirectedPolymer.Internal.BasicRenewal
