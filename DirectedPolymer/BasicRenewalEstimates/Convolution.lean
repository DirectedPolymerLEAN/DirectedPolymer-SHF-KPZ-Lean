module

public import DirectedPolymer.Renewal.KernelConvolution
import Mathlib.Tactic

/-! Elementary support, nonnegativity and monotonicity for the approved convolution.

The two order proofs adapt the Google DeepMind formal-papers/PaperLib proofs
`discreteRenewalConv_nonneg` and `discreteRenewalConv_mono` at commit
91adefe6461210c45db016e24d90cbff62062886 (Apache-2.0). The changes preserve the
actual absolute starting time after each positive gap. Source/license evidence
is in docs/SOURCES.md.
-/

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem convolution_eq_zero_of_duration_lt (K : ℕ → ℕ+ → ℝ)
    (k m n : ℕ) (hmn : m ≤ n) (h : n - m < k) :
    renewalKernelConvolution K k m n hmn = 0 := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
    rw [renewalKernelConvolution]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    have hres : n - (m + (j.val + 1)) < k := by omega
    rw [ih (m + (j.val + 1)) n (by omega) hres, mul_zero]

theorem convolution_nonneg (K : ℕ → ℕ+ → ℝ) (hK : ∀ i r, 0 ≤ K i r)
    (k m n : ℕ) (hmn : m ≤ n) :
    0 ≤ renewalKernelConvolution K k m n hmn := by
  induction k generalizing m n with
  | zero =>
    rw [renewalKernelConvolution]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [renewalKernelConvolution]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hK m _) (ih _ _ _)

theorem convolution_mono (K L : ℕ → ℕ+ → ℝ)
    (hK : ∀ i r, 0 ≤ K i r) (hKL : ∀ i r, K i r ≤ L i r)
    (k m n : ℕ) (hmn : m ≤ n) :
    renewalKernelConvolution K k m n hmn ≤ renewalKernelConvolution L k m n hmn := by
  have hL : ∀ i r, 0 ≤ L i r := fun i r => (hK i r).trans (hKL i r)
  induction k generalizing m n with
  | zero => rw [renewalKernelConvolution, renewalKernelConvolution]
  | succ k ih =>
    rw [renewalKernelConvolution, renewalKernelConvolution]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul (hKL m _) (ih _ _ _)
        (convolution_nonneg K hK k _ _ _) (hL m _)

end
end DirectedPolymer.Internal.BasicRenewal
