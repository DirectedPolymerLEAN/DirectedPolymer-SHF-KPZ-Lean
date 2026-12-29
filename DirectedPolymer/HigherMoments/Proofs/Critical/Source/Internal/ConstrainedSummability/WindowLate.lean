/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConstrainedSummability.WindowLate.
Original source fingerprint: 3004d2be0bdfbf29dc60ce1ddc03ee393178885620034ca61fbfa795b9de2e26.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.WindowMoments
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.WindowScalars
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.WalkPinningFractionalMomentTimeWindow

/-! The late part of the finite-window estimate4.25 of Birkner--Sun (2010),
using the actual completed uniform time-window theorem4.26. -/

open scoped BigOperators Classical
open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
public section

theorem late_moment_sum_eventually_lt {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ+ in atTop,
      (∑ i ∈ Finset.Ico (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ) L.val,
        ((∑ s : WalkSteps d i,
          Real.rpow (walkPinningRenewalConstrainedPartitionFunction hd
            (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ((9 : ℝ) / 10)) /
              (2 * (d : ℝ)) ^ i) *
        Real.rpow ((L.val - i : ℕ) : ℝ) (-(4 / 5 : ℝ))) < η := by
  have htime := walk_pinning_renewal_constrained_fractional_moments_time_window_decay
    hd hd4 (1 / 4 : ℝ) (9 / 10 : ℝ) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (η / 12) (div_pos hη (by norm_num))
  have ha : 1 - (1 / 4 : ℝ) = 3 / 4 := by norm_num
  have hs : 2 - 2 * (9 / 10 : ℝ) = 1 / 5 := by norm_num
  simp only [ha, hs, Real.rpow_eq_pow] at htime ⊢
  filter_upwards [htime] with L hLtime
  let A : ℕ → ℝ := fun i =>
    (∑ s : WalkSteps d i,
      (walkPinningRenewalConstrainedPartitionFunction hd
        (Nat.le_trans (Nat.le_succ 3) hd4) (1 + (L : ℝ)⁻¹) s) ^ ((9 : ℝ) / 10)) /
          (2 * (d : ℝ)) ^ i
  let m : ℕ := (TimeWindow.lowerEndpoint (3 / 4 : ℝ) L : ℕ)
  let W : ℝ := (L : ℝ) ^ (1 / 5 : ℝ)
  let B : ℝ := (η / 12) / W
  have hW : 0 < W := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (L : ℝ)) _
  have hB : 0 ≤ B := div_nonneg (div_nonneg hη.le (by norm_num)) hW.le
  have hlate (i : ℕ) (hi : i ∈ Finset.Ico m L.val) : A i ≤ B := by
    obtain ⟨hmi, hiL⟩ := Finset.mem_Ico.mp hi
    have hlow : (L : ℝ) ^ (3 / 4 : ℝ) ≤ (i : ℝ) :=
      (TimeWindow.lower_endpoint_ge (3 / 4 : ℝ) L).trans (Nat.cast_le.mpr hmi)
    apply (le_div_iff₀ hW).mpr
    rw [mul_comm]
    exact (hLtime i hlow hiL.le).le
  have hsub : Finset.Ico m L.val ⊆ Finset.range L.val := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  change (∑ i ∈ Finset.Ico m L.val,
    A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) < η
  have hsum : (∑ i ∈ Finset.Ico m L.val,
      A i * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ))) ≤ η / 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico m L.val,
          B * ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) := by
        exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
          (hlate i hi) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = B * ∑ i ∈ Finset.Ico m L.val,
          ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ B * ∑ i ∈ Finset.range L.val,
          ((L.val - i : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ B * (6 * W) := mul_le_mul_of_nonneg_left
        (sum_reverse_negative_power_le L.val) hB
      _ = η / 2 := by
        dsimp only [B]
        rw [show η / 12 / W * (6 * W) = 6 * (η / 12 / W * W) by ring,
          div_mul_cancel₀ _ hW.ne']
        ring
  exact hsum.trans_lt (by linarith only [hη])

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
