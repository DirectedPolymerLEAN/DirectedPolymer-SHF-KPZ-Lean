module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.CountEstimate

set_option autoImplicit false
open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem renewalCountLaplaceTransform_le_of_finite_gap_moment : (
∀ (K : PMF ℕ+) (a q : ℝ), 0 ≤ a → 0 < q → q ≤ 1 →
  letI : MeasurableSpace ℕ+ := ⊤
  MeasureTheory.Integrable (fun r : ℕ+ => Real.rpow (r : ℝ) q) K.toMeasure →
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
    renewalCountLaplaceTransform K a n ≤
      Real.exp (-a * (k : ℝ)) +
        (k : ℝ) * (∫ r : ℕ+, Real.rpow (r : ℝ) q ∂K.toMeasure) *
          Real.rpow (n : ℝ) (-q)
) :=
by
  intro K a q ha hq0 hq1
  let : MeasurableSpace ℕ+ := ⊤
  intro hi n hn k hk
  exact (Estimates.renewal_count_transform_le_gap_moment K a q ha hq0 hq1 n k hn hk hi).trans_eq
    (add_comm _ _)

end
end DirectedPolymer.Internal.RenewalCounts
