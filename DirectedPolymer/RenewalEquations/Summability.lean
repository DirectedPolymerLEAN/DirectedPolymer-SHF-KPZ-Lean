module

public import DirectedPolymer.BasicRenewalEstimates.ConvolutionTotals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Summability from a renewal inequality

The argument for finite partial sums indexed by the natural numbers adapts
`Internal/DefectiveConvolution.lean` in the full-path overlap formalization.
It rearranges finite nonnegative sums and uses Mathlib’s criterion for
summability via bounded partial sums. The conversion to positive gaps is
proved separately. See docs/SOURCES.md.
-/

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section
namespace NatConvolution

theorem sum_range_convolution_le (a q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hq : ∀ n, 0 ≤ q n) (M : ℕ) :
    (∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) ≤
      (∑ i ∈ Finset.range M, q i) * (∑ j ∈ Finset.range M, a j) := by
  rw [Finset.sum_range_diag_flip M (fun i j => q i * a j), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le M i)) (fun j _ _ => ha j)) (hq i)

/-- Uniform bounds on all finite partial sums, without assuming summability of `a`. -/
theorem sum_range_le_of_defective_convolution (a b q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 ≤ q n)
    (hb_sum : Summable b) (hq_sum : Summable q) (hq_mass : (∑' n, q n) < 1)
    (hrec : ∀ n, a n ≤ b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i))
    (M : ℕ) :
    (∑ n ∈ Finset.range M, a n) ≤ (∑' n, b n) / (1 - ∑' n, q n) := by
  have hA : 0 ≤ ∑ n ∈ Finset.range M, a n := Finset.sum_nonneg (fun n _ => ha n)
  have h : (∑ n ∈ Finset.range M, a n) ≤
      (∑' n, b n) + (∑' n, q n) * (∑ n ∈ Finset.range M, a n) := by
    calc
      _ ≤ ∑ n ∈ Finset.range M,
          (b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) :=
        Finset.sum_le_sum (fun n _ => hrec n)
      _ = (∑ n ∈ Finset.range M, b n) +
          ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), q i * a (n - i) :=
        Finset.sum_add_distrib
      _ ≤ (∑' n, b n) +
          (∑ i ∈ Finset.range M, q i) * (∑ n ∈ Finset.range M, a n) :=
        add_le_add (hb_sum.sum_le_tsum _ (fun n _ => hb n))
          (sum_range_convolution_le a q ha hq M)
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hq_sum.sum_le_tsum _ (fun n _ => hq n)) hA)
  apply (le_div_iff₀ (sub_pos.mpr hq_mass)).2
  linarith only [h]

/-- A nonnegative renewal inequality with a summable source and kernel mass
strictly below one has a summable solution, with the geometric-series bound. -/
theorem summable_of_defective_convolution (a b q : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 ≤ q n)
    (hb_sum : Summable b) (hq_sum : Summable q) (hq_mass : (∑' n, q n) < 1)
    (hrec : ∀ n, a n ≤ b n + ∑ i ∈ Finset.range (n + 1), q i * a (n - i)) :
    Summable a ∧ (∑' n, a n) ≤ (∑' n, b n) / (1 - ∑' n, q n) := by
  have hbound := sum_range_le_of_defective_convolution a b q ha hb hq hb_sum hq_sum hq_mass hrec
  exact ⟨summable_of_sum_range_le ha hbound, Real.tsum_le_of_sum_range_le ha hbound⟩

end NatConvolution

open DirectedPolymer.Internal.BasicRenewal

theorem zeroExtendedGapWeight_nonneg (q : ℕ+ → ℝ) (hq : ∀ r, 0 ≤ q r) :
    ∀ n, 0 ≤ zeroExtendedGapWeight q n := by
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact hq ⟨n+1, Nat.succ_pos n⟩

theorem sum_zeroExtendedGapWeight (q : ℕ+ → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), zeroExtendedGapWeight q i * a (n-i)) =
      ∑ j : Fin n, q ⟨j.val+1, Nat.succ_pos j.val⟩ * a (n-(j.val+1)) := by
  rw [Finset.sum_range_succ']
  simp only [zeroExtendedGapWeight, zero_mul, add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun j => q ⟨j+1, Nat.succ_pos j⟩ * a (n-(j+1))) n).symm

end
end DirectedPolymer.Internal.RenewalEquations
