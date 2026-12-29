module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_initial_values : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  renewalCountLaplaceTransform K a 0 = 1 ∧
    renewalCountLaplaceTransform K 0 n = 1
) := by
  intro K a n
  exact ⟨Basic.renewal_count_transform_zero K a,
    Basic.renewal_count_transform_zero_penalty K n⟩

end
end DirectedPolymer.Internal.RenewalCounts
