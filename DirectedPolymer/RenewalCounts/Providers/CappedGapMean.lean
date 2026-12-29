module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.CappedGapEstimate

set_option autoImplicit false
open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean : (
∀ (K : PMF ℕ+) (a : ℝ), 0 ≤ a →
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
    renewalCountLaplaceTransform K a n ≤ Real.exp (-a * (k : ℝ)) +
      ((k : ℝ) / (n : ℝ)) *
        ∑' r : ℕ+, (K r).toReal * (min (r : ℕ) n : ℝ)
) :=
by
  intro K a ha n hn k hk
  exact Estimates.renewal_count_transform_le_capped_gap_mean K a ha n k hn hk

end
end DirectedPolymer.Internal.RenewalCounts
