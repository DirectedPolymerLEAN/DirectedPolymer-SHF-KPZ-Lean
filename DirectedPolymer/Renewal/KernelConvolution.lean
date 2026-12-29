module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Finite convolution of real weights over strictly positive gaps on forward time intervals. -/

set_option linter.unusedVariables false
open scoped BigOperators
namespace DirectedPolymer
public section

/-- Sum of product gap weights over chains from m to n with exactly k positive gaps.
The weight may depend on its absolute starting time; gap-only kernels ignore that argument. -/
@[expose] noncomputable def renewalKernelConvolution
    (K : ℕ → ℕ+ → ℝ) : ℕ → (m n : ℕ) → m ≤ n → ℝ
  | 0, m, n, _ => if m = n then 1 else 0
  | k + 1, m, n, hmn =>
      ∑ j : Fin (n - m),
        K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
          renewalKernelConvolution K k (m + (j.val + 1)) n (by omega)

end
end DirectedPolymer
