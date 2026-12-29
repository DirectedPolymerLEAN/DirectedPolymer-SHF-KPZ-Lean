-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Lean.Elab.Tactic.Omega
import DirectedPolymer.RenewalEquations.Providers.Self

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalMassFunction_self : (
∀ (K : ℕ → ℕ+ → ℝ) (m : ℕ),
  renewalMassFunction K m m (Nat.le_refl m) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalEquations.renewalMassFunction_self
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
