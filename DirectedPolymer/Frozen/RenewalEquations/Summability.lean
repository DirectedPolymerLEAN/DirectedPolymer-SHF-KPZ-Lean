-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Lean.Elab.Tactic.Omega
import DirectedPolymer.RenewalEquations.Providers.Summability

open scoped BigOperators
namespace DirectedPolymer
public section

theorem summable_and_tsum_le_of_renewal_convolution_inequality : (
∀ (a b : ℕ → ℝ) (q : ℕ+ → ℝ),
  (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → (∀ r, 0 ≤ q r) →
  Summable b → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ b n +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  Summable a ∧ (∑' n : ℕ, a n) ≤
    (∑' n : ℕ, b n) / (1 - ∑' r : ℕ+, q r)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalEquations.summable_and_tsum_le_of_renewal_convolution_inequality
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
