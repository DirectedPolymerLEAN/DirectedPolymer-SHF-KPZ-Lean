-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Lean.Elab.Tactic.Omega
import DirectedPolymer.RenewalEquations.Providers.FirstGap

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalMassFunction_eq_sum_first_gap : (
∀ (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n), m < n →
  renewalMassFunction K m n hmn =
    ∑ j : Fin (n - m),
      K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
        renewalMassFunction K (m + (j.val + 1)) n (by have := j.isLt; omega)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalEquations.renewalMassFunction_eq_sum_first_gap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
