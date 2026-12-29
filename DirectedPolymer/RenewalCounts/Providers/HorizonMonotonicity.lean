module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_antitone_horizon : (
∀ (K : PMF ℕ+) (a : ℝ), 0 ≤ a →
  Antitone (renewalCountLaplaceTransform K a)
) := by
  intro K a ha
  exact Basic.renewal_count_transform_antitone K a ha

end
end DirectedPolymer.Internal.RenewalCounts
