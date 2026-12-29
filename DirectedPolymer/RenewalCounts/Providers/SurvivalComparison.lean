module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Comparison

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_le_of_survival_le : (
∀ (K J : PMF ℕ+),
  (∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then (K r).toReal else 0) ≤
    ∑' r : ℕ+, if m ≤ r then (J r).toReal else 0) →
  ∀ (a : ℝ), 0 ≤ a → ∀ n : ℕ,
    renewalCountLaplaceTransform K a n ≤ renewalCountLaplaceTransform J a n
) := by
  exact Basic.renewal_count_transform_le_of_survival_le

end
end DirectedPolymer.Internal.RenewalCounts
