module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_antitone_penalty : (
∀ (K : PMF ℕ+) (n : ℕ),
  Antitone (fun a : ℝ => renewalCountLaplaceTransform K a n)
) := by
  exact Basic.renewal_count_transform_antitone_penalty

end
end DirectedPolymer.Internal.RenewalCounts
