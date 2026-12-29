module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.BasicRenewalEstimates.Convolution
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Pointwise bounds for renewal probabilities with possibly terminating, start-dependent gap laws. -/

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem mass_self (K : ℕ → ℕ+ → ℝ) (m : ℕ) (hmm : m ≤ m) :
    renewalMassFunction K m m hmm = 1 := by
  simp only [renewalMassFunction, Nat.sub_self, zero_add, Finset.sum_range_succ,
    Finset.sum_range_zero, renewalKernelConvolution, ite_true]

theorem sum_convolution_eq_mass (K : ℕ → ℕ+ → ℝ) (m n : ℕ)
    (hmn : m ≤ n) (M : ℕ) (hM : n - m + 1 ≤ M) :
    (∑ k ∈ Finset.range M, renewalKernelConvolution K k m n hmn) =
      renewalMassFunction K m n hmn := by
  symm
  unfold renewalMassFunction
  apply Finset.sum_subset (Finset.range_mono hM)
  intro k _ hk
  have hk0 : ¬ k < n - m + 1 := by simpa only [Finset.mem_range] using hk
  exact convolution_eq_zero_of_duration_lt K k m n hmn (by omega)

theorem mass_firstgap (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n) (hlt : m < n) :
    renewalMassFunction K m n hmn =
      ∑ j : Fin (n - m), K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
        renewalMassFunction K (m + (j.val + 1)) n (by have := j.isLt; omega) := by
  unfold renewalMassFunction
  rw [Finset.sum_range_succ']
  have hz : renewalKernelConvolution K 0 m n hmn = 0 := by
    rw [renewalKernelConvolution]
    exact ite_eq_right (Nat.ne_of_lt hlt)
  rw [hz, add_zero]
  change (∑ k ∈ Finset.range (n - m),
    ∑ j : Fin (n - m), K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
      renewalKernelConvolution K k (m + (j.val + 1)) n (by have := j.isLt; omega)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  exact sum_convolution_eq_mass K (m + (j.val + 1)) n (by have := j.isLt; omega)
    (n - m) (by have := j.isLt; omega)

theorem firstgap_sum_le_tsum (K : ℕ → ℕ+ → ℝ) (hK : ∀ i r, 0 ≤ K i r)
    (hs : ∀ i, Summable (K i)) (m D : ℕ) :
    (∑ j : Fin D, K m ⟨j.val + 1, Nat.succ_pos j.val⟩) ≤ ∑' r : ℕ+, K m r := by
  let e : Fin D → ℕ+ := fun j => ⟨j.val + 1, Nat.succ_pos j.val⟩
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg PNat.val h)
  rw [← tsum_fintype (L := .unconditional _) (fun j : Fin D => K m ⟨j.val + 1, Nat.succ_pos j.val⟩)]
  exact Summable.tsum_le_tsum_of_inj e he (fun r _ => hK m r) (fun _ => le_rfl)
    (hasSum_fintype _).summable (hs m)

theorem mass_nonneg_and_le_one (K : ℕ → ℕ+ → ℝ)
    (hK : ∀ i r, 0 ≤ K i r) (hs : ∀ i, Summable (K i))
    (hrow : ∀ i, (∑' r : ℕ+, K i r) ≤ 1) :
    ∀ (m n : ℕ) (hmn : m ≤ n),
      0 ≤ renewalMassFunction K m n hmn ∧ renewalMassFunction K m n hmn ≤ 1 := by
  have upper : ∀ D : ℕ, ∀ (m n : ℕ) (hmn : m ≤ n), n - m = D →
      renewalMassFunction K m n hmn ≤ 1 := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro m n hmn hD
      by_cases heq : m = n
      · subst n
        rw [mass_self]
      have hlt : m < n := lt_of_le_of_ne hmn heq
      rw [mass_firstgap K m n hmn hlt]
      calc
        _ ≤ ∑ j : Fin (n - m), K m ⟨j.val + 1, Nat.succ_pos j.val⟩ * 1 := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (hK m _)
          exact ih (n - (m + (j.val + 1))) (by have := j.isLt; omega)
            (m + (j.val + 1)) n (by have := j.isLt; omega) rfl
        _ = ∑ j : Fin (n - m), K m ⟨j.val + 1, Nat.succ_pos j.val⟩ := by
          simp only [mul_one]
        _ ≤ ∑' r : ℕ+, K m r := firstgap_sum_le_tsum K hK hs m (n - m)
        _ ≤ 1 := hrow m
  intro m n hmn
  constructor
  · exact Finset.sum_nonneg (fun k _ => convolution_nonneg K hK k m n hmn)
  · exact upper (n - m) m n hmn rfl

end
end DirectedPolymer.Internal.BasicRenewal
