module

public import DirectedPolymer.BasicRenewalEstimates.MassFunctionBound

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem renewalMassFunction_nonneg_and_le_one : (
∀ (K : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i, Summable (K i)) →
  (∀ i, (∑' r : ℕ+, K i r) ≤ 1) →
  ∀ (m n : ℕ) (hmn : m ≤ n),
    0 ≤ renewalMassFunction K m n hmn ∧ renewalMassFunction K m n hmn ≤ 1
) :=
by
  intro K hK hs hrow
  exact mass_nonneg_and_le_one K hK hs hrow

end
end DirectedPolymer.Internal.BasicRenewal
