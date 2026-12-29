module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningDefinitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The extended collision threshold controls the finite variance and the real
pinning reward; finite walk-pinning fractional moments increase with that reward.
Adapted from the private Path Overlap CollisionMomentBound proof. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical
public section

theorem threshold_variance_bound (χ G : ℝ≥0∞) (hG : 0 < G.toReal)
    (hχG : χ * G ≤ 1) : χ ≠ ∞ ∧ χ.toReal ≤ G.toReal⁻¹ := by
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hG
    exact (lt_irrefl 0) hG
  constructor
  · intro h
    rw [h, ENNReal.top_mul hG0] at hχG
    exact (not_le_of_gt ENNReal.one_lt_top) hχG
  · have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hχG
    rw [ENNReal.toReal_mul, ENNReal.toReal_one] at hreal
    simpa only [one_div] using (le_div_iff₀ hG).2 hreal

theorem averaged_moment_mono_variance {d : ℕ} (hd : 0 < d) (N : ℕ)
    {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hγ : 0 ≤ γ) :
    (∑ s : Source.WalkSteps d N, Real.rpow
      (Source.walkPinningPartitionFunction hd (Real.log (1 + a)) s) γ) /
        (2 * (d : ℝ)) ^ N ≤
    (∑ s : Source.WalkSteps d N, Real.rpow
      (Source.walkPinningPartitionFunction hd (Real.log (1 + b)) s) γ) /
        (2 * (d : ℝ)) ^ N := by
  have hlog : Real.log (1 + a) ≤ Real.log (1 + b) :=
    Real.log_le_log (by linarith only [ha]) (by linarith only [hab])
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) N)
  apply Finset.sum_le_sum
  intro s _
  simpa only [Real.rpow_eq_pow] using Real.rpow_le_rpow
    (Source.Auxiliary.walkPinningPartitionFunction_pos hd (Real.log (1 + a)) s).le
    (Source.Auxiliary.walkPinningPartitionFunction_mono_reward hd s hlog) hγ

end
end DirectedPolymer.Internal.HigherMoments.Critical
