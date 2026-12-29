module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.Frozen.BasicRenewalEstimates.ConvolutionMonotone
import Mathlib.Tactic

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem renewalMassFunction_mono : (
∀ (K L : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i r, K i r ≤ L i r) →
  ∀ (m n : ℕ) (hmn : m ≤ n),
    renewalMassFunction K m n hmn ≤ renewalMassFunction L m n hmn
) :=
by
  intro K L hK hKL m n hmn
  unfold renewalMassFunction
  apply Finset.sum_le_sum
  intro k _
  exact DirectedPolymer.renewalKernelConvolution_mono K L hK hKL k m n hmn

end
end DirectedPolymer.Internal.RenewalEquations
