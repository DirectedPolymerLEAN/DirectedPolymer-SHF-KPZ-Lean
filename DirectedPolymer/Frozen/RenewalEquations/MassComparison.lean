-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Lean.Elab.Tactic.Omega
import DirectedPolymer.RenewalEquations.Providers.MassComparison

open scoped BigOperators
namespace DirectedPolymer
public section

theorem renewalMassFunction_mono : (
∀ (K L : ℕ → ℕ+ → ℝ),
  (∀ i r, 0 ≤ K i r) → (∀ i r, K i r ≤ L i r) →
  ∀ (m n : ℕ) (hmn : m ≤ n),
    renewalMassFunction K m n hmn ≤ renewalMassFunction L m n hmn
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalEquations.renewalMassFunction_mono
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
