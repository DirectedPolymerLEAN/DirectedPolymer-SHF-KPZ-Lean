module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_pos_and_le_one : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  0 < renewalCountLaplaceTransform K a n ∧
    (0 ≤ a → renewalCountLaplaceTransform K a n ≤ 1)
) := by
  intro K a n
  exact ⟨Basic.renewal_count_transform_pos K a n,
    fun ha => Basic.renewal_count_transform_le_one K a ha n⟩

end
end DirectedPolymer.Internal.RenewalCounts
