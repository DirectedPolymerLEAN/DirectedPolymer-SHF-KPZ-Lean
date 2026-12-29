module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.CountRecurrence
import DirectedPolymer.RenewalCounts.Proofs.Basic.TailOrder
import Lean.Elab.Tactic.Omega

/-!
# Comparison of renewal counts by stochastic ordering of the gaps

The first-gap decomposition and finite summation by parts adapt the earlier
full-path overlap argument for a constrained walk in `ConstrainedComparison.lean`.
Here strong induction on the remaining time gives the comparison for homogeneous
gap laws. See docs/SOURCES.md for the two formulations.
-/

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal.RenewalCounts.Basic
public section

theorem renewal_count_transform_le_of_survival_le
    (K J : PMF ℕ+)
    (htail : ∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then (K r).toReal else 0) ≤
      ∑' r : ℕ+, if m ≤ r then (J r).toReal else 0)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    renewalCountLaplaceTransform K a N ≤ renewalCountLaplaceTransform J a N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rw [renewal_count_transform_first_gap_range K a N,
      renewal_count_transform_first_gap_range J a N]
    calc
      _ ≤ (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) +
          Real.exp (-a) *
            ∑ j ∈ Finset.range N,
              (K (Nat.succPNat j)).toReal *
                renewalCountLaplaceTransform J a (N - (j + 1)) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum
        intro j hj
        have hjN := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_left (ih (N - (j + 1)) (by omega))
          ENNReal.toReal_nonneg
      _ ≤ _ := renewal_gap_transition_le_of_survival_le
        (fun r => (K r).toReal) (fun r => (J r).toReal)
        (pmf_real_hasSum K) (pmf_real_hasSum J) htail
        (renewalCountLaplaceTransform J a)
        (renewal_count_transform_antitone J a ha)
        (renewal_count_transform_le_one J a ha)
        (Real.exp (-a)) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) N

end
end DirectedPolymer.Internal.RenewalCounts.Basic
