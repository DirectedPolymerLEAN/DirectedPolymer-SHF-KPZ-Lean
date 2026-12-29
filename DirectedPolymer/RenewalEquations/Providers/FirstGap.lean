module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.BasicRenewalEstimates.MassFunctionBound
import Mathlib.Tactic

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem renewalMassFunction_eq_sum_first_gap : (
∀ (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n), m < n →
  renewalMassFunction K m n hmn =
    ∑ j : Fin (n - m),
      K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
        renewalMassFunction K (m + (j.val + 1)) n (by have := j.isLt; omega)
) :=
by
  intro K m n hmn hlt
  exact DirectedPolymer.Internal.BasicRenewal.mass_firstgap K m n hmn hlt

end
end DirectedPolymer.Internal.RenewalEquations
