module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCount_le_horizon : (
∀ (n : ℕ) (r : ↥(Finset.Icc (1 : ℕ) n) → ℕ+),
  renewalCount n r ≤ n
) := by
  exact Basic.renewal_count_le_horizon

end
end DirectedPolymer.Internal.RenewalCounts
