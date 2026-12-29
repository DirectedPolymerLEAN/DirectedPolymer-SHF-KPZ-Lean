module

public import DirectedPolymer.BasicRenewalEstimates.ConvolutionTotals

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem renewalMassFunction_summable_and_tsum_of_tsum_lt_one : (
∀ (p : ℕ+ → ℝ), (∀ r, 0 ≤ p r) → Summable p →
  (∑' r : ℕ+, p r) < 1 → ∀ m : ℕ,
    Summable (fun ℓ : ℕ =>
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
    (∑' ℓ : ℕ,
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) =
        1 / (1 - ∑' r : ℕ+, p r)
) :=
by exact renewal_mass_summable_and_tsum

end
end DirectedPolymer.Internal.BasicRenewal
