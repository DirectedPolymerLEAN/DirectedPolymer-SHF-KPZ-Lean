module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.CountRecurrence

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_eq_first_gap : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  renewalCountLaplaceTransform K a n =
    (∑' r : ℕ+, if n < (r : ℕ) then (K r).toReal else 0) +
      Real.exp (-a) *
        ∑ j : Fin n,
          (K ⟨j.val + 1, Nat.succ_pos j.val⟩).toReal *
            renewalCountLaplaceTransform K a (n - (j.val + 1))
) := by
  exact Basic.renewal_count_transform_first_gap_fin

end
end DirectedPolymer.Internal.RenewalCounts
