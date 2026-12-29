-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Lean.Elab.Tactic.Omega
import DirectedPolymer.RenewalEquations.Providers.InequalityComparison

open scoped BigOperators
namespace DirectedPolymer
public section

theorem le_of_renewal_convolution_inequalities : (
∀ (q : ℕ+ → ℝ), (∀ r, 0 ≤ q r) →
  ∀ (b a c : ℕ → ℝ),
    (∀ n, a n ≤ b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
    (∀ n, b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * c (n - (j.val + 1)) ≤ c n) →
    ∀ n, a n ≤ c n
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalEquations.le_of_renewal_convolution_inequalities
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
