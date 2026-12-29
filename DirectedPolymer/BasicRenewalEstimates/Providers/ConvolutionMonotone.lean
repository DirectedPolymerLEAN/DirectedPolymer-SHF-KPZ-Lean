module

public import DirectedPolymer.BasicRenewalEstimates.Convolution

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem renewalKernelConvolution_mono : (
∀ (K L : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i r, K i r ≤ L i r) →
  ∀ (k m n : ℕ) (hmn : m ≤ n),
    renewalKernelConvolution K k m n hmn ≤ renewalKernelConvolution L k m n hmn
) :=
by exact convolution_mono

end
end DirectedPolymer.Internal.BasicRenewal
