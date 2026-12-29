module

public import DirectedPolymer.BasicRenewalEstimates.Convolution
public import DirectedPolymer.Renewal.RenewalMassFunction
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Cauchy-product totals and the defective renewal total for positive gap weights.

The infinite-sum arguments use the pinned Mathlib Cauchy product and geometric
series. The exact finite positive-gap and absolute-start conversions are proved
here. See docs/SOURCES.md for the mathematical sources and Lean credits
for the renewal estimates.
-/

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem convolution_homogeneous_translation (p : ℕ+ → ℝ)
    (k m n : ℕ) (hmn : m ≤ n) :
    renewalKernelConvolution (fun _ r => p r) k m n hmn =
      renewalKernelConvolution (fun _ r => p r) k 0 (n - m) (Nat.zero_le _) := by
  induction k generalizing m n with
  | zero =>
    by_cases h : m = n
    · subst n
      simp only [renewalKernelConvolution, Nat.sub_self, ite_true]
    · have hsub : (0 : ℕ) ≠ n - m := by omega
      simp only [renewalKernelConvolution, ite_eq_right h, ite_eq_right hsub]
  | succ k ih =>
    rw [renewalKernelConvolution, renewalKernelConvolution]
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    rw [ih (m + (j.val + 1)) n (by omega),
      ih (0 + (j.val + 1)) (n - m) (by omega)]
    have heq : n - (m + (j.val + 1)) = n - m - (0 + (j.val + 1)) := by omega
    rw [heq]

@[expose] def zeroExtendedGapWeight (p : ℕ+ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p ⟨n + 1, Nat.succ_pos n⟩

theorem zeroExtendedGapWeight_coe (p : ℕ+ → ℝ) (r : ℕ+) :
    zeroExtendedGapWeight p (r : ℕ) = p r := by
  obtain ⟨r, hr⟩ := r
  cases r with
  | zero => omega
  | succ n => rfl

theorem zeroExtendedGapWeight_summable_and_tsum (p : ℕ+ → ℝ) (hp : Summable p) :
    Summable (zeroExtendedGapWeight p) ∧
      (∑' n : ℕ, zeroExtendedGapWeight p n) = ∑' r : ℕ+, p r := by
  have hpos : Summable (fun r : ℕ+ => zeroExtendedGapWeight p (r : ℕ)) := by
    simpa only [zeroExtendedGapWeight_coe] using hp
  have hs : Summable (zeroExtendedGapWeight p) := summable_pnat_iff_summable_nat.mp hpos
  refine ⟨hs, ?_⟩
  rw [← tsum_pnat_eq_tsum_of_eq_zero (f := zeroExtendedGapWeight p) (by rfl)]
  exact tsum_congr (zeroExtendedGapWeight_coe p)

theorem convolution_homogeneous_succ (p : ℕ+ → ℝ) (k n : ℕ) :
    renewalKernelConvolution (fun _ r => p r) (k + 1) 0 n (Nat.zero_le _) =
      ∑ j : Fin n, p ⟨j.val + 1, Nat.succ_pos j.val⟩ *
        renewalKernelConvolution (fun _ r => p r) k 0 (n - (j.val + 1)) (Nat.zero_le _) := by
  rw [renewalKernelConvolution]
  apply Finset.sum_congr rfl
  intro j _
  rw [convolution_homogeneous_translation p k _ _ _]
  simp only [Nat.zero_add]

theorem convolution_homogeneous_succ_cauchy (p : ℕ+ → ℝ) (k n : ℕ) :
    renewalKernelConvolution (fun _ r => p r) (k + 1) 0 n (Nat.zero_le _) =
      ∑ j ∈ Finset.range (n + 1), zeroExtendedGapWeight p j *
        renewalKernelConvolution (fun _ r => p r) k 0 (n - j) (Nat.zero_le _) := by
  rw [convolution_homogeneous_succ, Finset.sum_range_succ']
  simp only [zeroExtendedGapWeight, zero_mul, add_zero]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    p ⟨j + 1, Nat.succ_pos j⟩ *
      renewalKernelConvolution (fun _ r => p r) k 0 (n - (j + 1)) (Nat.zero_le _)) n

theorem convolution_homogeneous_hasSum (p : ℕ+ → ℝ) (hp : Summable p) (k : ℕ) :
    HasSum (fun n : ℕ => renewalKernelConvolution (fun _ r => p r) k 0 n (Nat.zero_le _))
      ((∑' r : ℕ+, p r) ^ k) := by
  induction k with
  | zero =>
    simpa only [renewalKernelConvolution, pow_zero] using hasSum_ite_eq' 0 (1 : ℝ)
  | succ k ih =>
    have hext := zeroExtendedGapWeight_summable_and_tsum p hp
    have habs : Summable (fun n : ℕ => ‖zeroExtendedGapWeight p n‖) := by
      simpa only [Real.norm_eq_abs] using hext.1.abs
    have hcabs : Summable (fun n : ℕ =>
        ‖renewalKernelConvolution (fun _ r => p r) k 0 n (Nat.zero_le _)‖) := by
      simpa only [Real.norm_eq_abs] using ih.summable.abs
    have hprod := hasSum_sum_range_mul_of_summable_norm habs hcabs
    have heq :
        (fun n : ℕ => renewalKernelConvolution (fun _ r => p r) (k + 1) 0 n (Nat.zero_le _)) =
        (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), zeroExtendedGapWeight p j *
          renewalKernelConvolution (fun _ r => p r) k 0 (n - j) (Nat.zero_le _)) :=
      funext (convolution_homogeneous_succ_cauchy p k)
    rw [heq]
    simpa only [hext.2, ih.tsum_eq, pow_succ'] using hprod

theorem convolution_summable_and_tsum (p : ℕ+ → ℝ) (hp : Summable p) (k m : ℕ) :
    Summable (fun ℓ : ℕ =>
      renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
    (∑' ℓ : ℕ,
      renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) =
        (∑' r : ℕ+, p r) ^ k := by
  have heq :
      (fun ℓ : ℕ => renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)) =
      (fun ℓ : ℕ => renewalKernelConvolution (fun _ r => p r) k 0 ℓ (Nat.zero_le _)) := by
    funext ℓ
    rw [convolution_homogeneous_translation, Nat.add_sub_cancel_left]
  rw [heq]
  exact ⟨(convolution_homogeneous_hasSum p hp k).summable,
    (convolution_homogeneous_hasSum p hp k).tsum_eq⟩

theorem renewal_mass_summable_and_tsum (p : ℕ+ → ℝ) (hp : ∀ r, 0 ≤ p r)
    (hs : Summable p) (hq : (∑' r : ℕ+, p r) < 1) (m : ℕ) :
    Summable (fun ℓ : ℕ =>
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) ∧
    (∑' ℓ : ℕ,
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) =
        1 / (1 - ∑' r : ℕ+, p r) := by
  let c : ℕ → ℕ → ℝ := fun k ℓ =>
    renewalKernelConvolution (fun _ r => p r) k m (m + ℓ) (Nat.le_add_right m ℓ)
  have hrow (k : ℕ) : Summable (c k) ∧ (∑' ℓ : ℕ, c k ℓ) = (∑' r : ℕ+, p r) ^ k :=
    convolution_summable_and_tsum p hs k m
  have hq0 : 0 ≤ ∑' r : ℕ+, p r := tsum_nonneg hp
  have hgeom := summable_geometric_of_lt_one hq0 hq
  have hfamily : Summable (fun z : ℕ × ℕ => c z.1 z.2) := by
    apply (summable_prod_of_nonneg (fun z : ℕ × ℕ =>
      convolution_nonneg (fun _ r => p r) (fun _ r => hp r) z.1 m (m + z.2)
        (Nat.le_add_right m z.2))).2
    exact ⟨fun k => (hrow k).1, hgeom.congr (fun k => (hrow k).2.symm)⟩
  have hu (ℓ : ℕ) :
      renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ) =
        ∑' k : ℕ, c k ℓ := by
    simp only [renewalMassFunction, Nat.add_sub_cancel_left]
    change (∑ k ∈ Finset.range (ℓ + 1), c k ℓ) = ∑' k : ℕ, c k ℓ
    symm
    apply tsum_eq_sum
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    exact convolution_eq_zero_of_duration_lt (fun _ r => p r) k m (m + ℓ)
      (Nat.le_add_right m ℓ) (by omega)
  have hufun := funext hu
  constructor
  · rw [hufun]
    exact hfamily.prod_symm.prod
  · calc
      (∑' ℓ : ℕ, renewalMassFunction (fun _ r => p r) m (m + ℓ) (Nat.le_add_right m ℓ)) =
          ∑' ℓ : ℕ, ∑' k : ℕ, c k ℓ := tsum_congr hu
      _ = ∑' k : ℕ, ∑' ℓ : ℕ, c k ℓ := hfamily.tsum_comm
      _ = ∑' k : ℕ, (∑' r : ℕ+, p r) ^ k := tsum_congr (fun k => (hrow k).2)
      _ = 1 / (1 - ∑' r : ℕ+, p r) := by
        simpa only [one_div] using tsum_geometric_of_lt_one hq0 hq

end
end DirectedPolymer.Internal.BasicRenewal
